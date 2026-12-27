module

public import FixedXC.SpatialWeakCharts
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! The paraboloid grid. Two witnesses between a grid point and an
endpoint force a sign on the last coefficient of a valid form that
vanishes at both points. This obstructs simultaneous endpoint splitting. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Spatial.Grid

variable {N m : ℕ}

abbrev Index (N : ℕ) := Fin N × Fin N

def point (p : Index N) : Point 3 :=
  WithLp.toLp 2 ![(p.1.val : ℝ),(p.2.val : ℝ),(p.1.val : ℝ)^2+(p.2.val : ℝ)^2]

def row (x y : ℝ) : Row 4 := ![1,x,y,x^2+y^2]

def lift (p : Index N) := row p.1.val p.2.val

def vertical : Row 4 := ![0,0,0,1]

def tangent (p : Index N) : Form := dotForm
  ![(p.1.val : ℝ)^2+(p.2.val : ℝ)^2,-2*(p.1.val : ℝ),-2*(p.2.val : ℝ),1]

theorem hom (e : Fin m → Index N) : homogenize (point ∘ e) = lift ∘ e := by
  funext i j
  fin_cases j <;> rfl

theorem tangent_value (p q : Index N) :
    tangent p (lift q) = ((q.1.val : ℝ) - p.1.val)^2 + ((q.2.val : ℝ) - p.2.val)^2 := by
  unfold tangent
  change ∑ i, lift q i * (![(p.1.val : ℝ)^2+(p.2.val : ℝ)^2,
    -2*(p.1.val : ℝ),-2*(p.2.val : ℝ),1] : Row 4) i = _
  rw [Fin.sum_univ_four]
  simp [lift,row]
  ring

theorem tangent_last (p : Index N) : tangent p vertical = 1 := by
  change ∑ i, vertical i * (![(p.1.val : ℝ)^2+(p.2.val : ℝ)^2,
    -2*(p.1.val : ℝ),-2*(p.2.val : ℝ),1] : Row 4) i = _
  rw [Fin.sum_univ_four]
  simp [vertical]

/-- Every sampled point has its own strict supporting affine test. -/
theorem tangent_zero (p q : Index N) : tangent p (lift q) = 0 ↔ q = p := by
  rw [tangent_value]
  constructor
  · intro h
    have h₁ : (q.1.val : ℝ) - p.1.val = 0 := by nlinarith
    have h₂ : (q.2.val : ℝ) - p.2.val = 0 := by nlinarith
    exact Prod.ext (Fin.ext (by exact_mod_cast sub_eq_zero.mp h₁))
      (Fin.ext (by exact_mod_cast sub_eq_zero.mp h₂))
  rintro rfl
  simp

def Inside (x z a : Fin N) := (x < z ∧ z < a) ∨ (a < z ∧ z < x)

def Hidden (S : Finset (Index N)) (p a : Index N) :=
  (∃ z : Fin N, (z,p.2) ∈ S ∧ Inside p.1 z a.1) ∧
  (∃ w : Fin N, (p.1,w) ∈ S ∧ Inside p.2 w a.2)

private theorem signs {x z a : Fin N} (h : Inside x z a) :
    (z.val : ℝ) - x.val ≠ 0 ∧ 0 < ((a.val : ℝ)-x.val) / (z.val-x.val : ℝ) ∧
      0 < ((a.val : ℝ)-x.val)*(a.val-z.val : ℝ) := by
  rcases h with ⟨hx,ha⟩ | ⟨ha,hx⟩
  · have h₁ : (x.val : ℝ) < z.val := by exact_mod_cast hx
    have h₂ : (z.val : ℝ) < a.val := by exact_mod_cast ha
    exact ⟨(sub_pos.mpr h₁).ne',div_pos (sub_pos.mpr (h₁.trans h₂)) (sub_pos.mpr h₁),
      mul_pos (sub_pos.mpr (h₁.trans h₂)) (sub_pos.mpr h₂)⟩
  have h₁ : (z.val : ℝ) < x.val := by exact_mod_cast hx
  have h₂ : (a.val : ℝ) < z.val := by exact_mod_cast ha
  exact ⟨(sub_neg.mpr h₁).ne,div_pos_of_neg_of_neg (sub_neg.mpr (h₂.trans h₁)) (sub_neg.mpr h₁),
    mul_pos_of_neg_of_neg (sub_neg.mpr (h₂.trans h₁)) (sub_neg.mpr h₂)⟩

private theorem det (x y z w a b : ℝ) :
    det4 (row x y) (row z y) (row x w) (row a b) =
      (z-x)*(w-y)*((a-x)*(a-z)+(b-y)*(b-w)) := by
  unfold det4
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp [Matrix.det_fin_three,mat,row,Fin.succAbove,Fin.lt_def]
  ring

private theorem relation (x y z w a b : ℝ) (hz : z-x ≠ 0) (hw : w-y ≠ 0) :
    row a b = row x y + ((a-x)/(z-x)) • (row z y - row x y) +
      ((b-y)/(w-y)) • (row x w - row x y) + ((a-x)*(a-z)+(b-y)*(b-w)) • vertical := by
  funext j
  fin_cases j <;> simp [row,vertical] <;> field_simp <;> ring

variable {S : Finset (Index N)} {p a : Index N} {e : Fin m → Index N} {l u i : Fin m}

theorem Hidden.nonpos (h : Hidden S p a) (g : Form) (hg : ∀ z ∈ S, 0 ≤ g (lift z))
    (hp : g (lift p) = 0) (ha : g (lift a) = 0) : g vertical ≤ 0 := by
  obtain ⟨⟨z,hz,hi⟩,⟨w,hw,hj⟩⟩ := h
  obtain ⟨hnz,h₁,hx⟩ := signs hi
  obtain ⟨hnw,h₂,hy⟩ := signs hj
  have h₃ := mul_nonneg h₁.le (hg _ hz)
  have h₄ := mul_nonneg h₂.le (hg _ hw)
  have he := congrArg g (relation _ _ _ _ a.1.val a.2.val hnz hnw)
  simp only [map_add,map_smul,map_sub,smul_eq_mul] at he
  unfold lift at ha hp
  rw [ha,hp,sub_zero,sub_zero] at he
  apply nonpos_of_mul_nonpos_right _ (add_pos hx hy)
  change 0 ≤ _ * g (row z.val p.2.val) at h₃
  change 0 ≤ _ * g (row p.1.val w.val) at h₄
  linarith only [he,h₃,h₄]

theorem Hidden.full (h : Hidden (Finset.univ.image e) (e i) (e l)) :
    Submodule.span ℝ (Set.range (lift ∘ e)) = ⊤ := by
  obtain ⟨⟨z,hz,hi⟩,⟨w,hw,hj⟩⟩ := h
  obtain ⟨hnz,_,hx⟩ := signs hi
  obtain ⟨hnw,_,hy⟩ := signs hj
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hz
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hw
  let M := mat (lift (e i)) (lift (e j)) (lift (e k)) (lift (e l))
  have hd : M.det ≠ 0 := by
    change det4 _ _ _ _ ≠ 0
    rw [hj,hk]
    unfold lift
    rw [det]
    exact mul_ne_zero (mul_ne_zero hnz hnw) (add_pos hx hy).ne'
  by_contra hne
  obtain ⟨g,hg,hsub⟩ := (Submodule.span ℝ (Set.range (lift ∘ e))).exists_le_ker_of_lt_top
    (lt_top_iff_ne_top.mpr hne)
  have hv (j) : g (lift (e j)) = 0 := hsub (Submodule.subset_span (Set.mem_range_self j))
  have hv' (t) : g (M t) = 0 := by
    fin_cases t
    · exact hv i
    · exact hv j
    · exact hv k
    · exact hv l
  apply hg
  apply LinearMap.ext
  intro x
  have he := cramer_evaluation M x g
  simp only [hv',mul_zero,Finset.sum_const_zero] at he
  exact (mul_eq_zero.mp he).resolve_left hd

theorem no_split (hl : Hidden (Finset.univ.image e) (e i) (e l))
    (hu : Hidden (Finset.univ.image e) (e i) (e u)) : ¬ SplitsAt (lift ∘ e) l u := by
  intro hs
  have hv (j) : 0 ≤ tangent (e i) ((lift ∘ e) j) := by
    rw [Function.comp_apply,tangent_value]
    positivity
  obtain ⟨g,h,hg,hh,hgn,hhn,eq⟩ := hs (tangent (e i)) hv
  have zero := (tangent_zero (e i) (e i)).mpr rfl
  rw [eq,LinearMap.add_apply] at zero
  have gz := le_antisymm (by linarith only [zero,show 0 ≤ h (lift (e i)) from hhn i])
    (show 0 ≤ g (lift (e i)) from hgn i)
  have hz : h (lift (e i)) = 0 := by linarith only [zero,gz]
  have g₁ := hl.nonpos g (by
    intro p hp
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp
    exact hgn j) gz hg
  have h₁ := hu.nonpos h (by
    intro p hp
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp
    exact hhn j) hz hh
  have hx := tangent_last (e i)
  rw [eq,LinearMap.add_apply] at hx
  linarith only [g₁,h₁,hx]

theorem no_signs (hl : l.val = 0) (hu : u.val+1 = m)
    (hl' : Hidden (Finset.univ.image e) (e i) (e l))
    (hu' : Hidden (Finset.univ.image e) (e i) (e u)) : ¬ EndSigns (lift ∘ e) l u := by
  intro hs
  exact no_split hl' hu' ((split_iff_signs hl hu hl'.full).mpr hs)

end FixedXC.Spatial.Grid
