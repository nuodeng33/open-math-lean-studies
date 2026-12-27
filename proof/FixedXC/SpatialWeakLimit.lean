module

public import FixedXC.SpatialWeak
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.AffineSpace.Combination

/-! A concrete limitation of the endpoint criterion. The ten points on
two copies of a convex pentagon defeat every choice of two ends. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Spatial

namespace Prism

abbrev Index := Fin 5 × Fin 2

def point (i : Index) : Point 3 :=
  WithLp.toLp 2 ![(i.1.val : ℝ),(i.1.val : ℝ)^2,(i.2.val : ℝ)]

def row (x z : ℝ) : Row 4 := ![1,x,x^2,z]

theorem hom {n : ℕ} (e : Fin n → Index) (i : Fin n) :
    homogenize (point ∘ e) i = row (e i).1.val (e i).2.val := by
  funext j
  fin_cases j <;> rfl

def side (a b s : ℝ) : Form := dotForm ![s*a*b,-s*(a+b),s,0]

theorem value (a b s x z : ℝ) : side a b s (row x z) = s*(x-a)*(x-b) := by
  change ∑ i, row x z i * (![s*a*b,-s*(a+b),s,0] : Row 4) i = _
  rw [Fin.sum_univ_four]
  simp [row]
  ring

theorem side_det (x z a b : ℝ) :
    det4 (row x z) (row a 0) (row a 1) (row b 0) = -(b-a)*(x-a)*(x-b) := by
  unfold det4
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp [Matrix.det_fin_three,mat,row,Fin.succAbove,Fin.lt_def]
  ring

private def sign (b : Bool) : ℤ := if b then 1 else -1

private theorem avoid_two : ∀ i j : Fin 5, ∃ (a b : Fin 5) (w : Bool), a ≠ b ∧
    (∀ x : Fin 5, 0 ≤ sign w * ((x.val:ℤ) - a.val) * ((x.val:ℤ) - b.val)) ∧
    0 < sign w * ((i.val:ℤ) - a.val) * ((i.val:ℤ) - b.val) ∧
    0 < sign w * ((j.val:ℤ) - a.val) * ((j.val:ℤ) - b.val) := by
  decide

/-- The same determinant tests an arbitrary point of the prism. -/
theorem side_det_at (W : Row 4) (s a b : ℝ) :
    s * det4 W (row a 0) (row a 1) (row b 0) = -(b-a) * side a b s W := by
  have he : side a b s W = ∑ i, W i * (![s*a*b,-s*(a+b),s,0] : Row 4) i := rfl
  unfold det4
  rw [he,Matrix.det_succ_row_zero,Fin.sum_univ_four, Fin.sum_univ_four]
  simp [Matrix.det_fin_three,mat,row,Fin.succAbove,Fin.lt_def]
  ring

def lift (x : Point 3) : Row 4 := Fin.cons 1 (fun i => x i)

theorem lift_point (i : Index) : lift (point i) = row i.1.val i.2.val := by
  funext j
  fin_cases j <;> rfl

def body := convexHull ℝ (Set.range point)

variable {I : Type} {p : I → Point 3} {x : Point 3}

private theorem combo (hx : x ∈ convexHull ℝ (Set.range p)) :
    ∃ (T : Finset I) (w : I → ℝ), (∀ i ∈ T, 0 ≤ w i) ∧ ∑ i ∈ T, w i = 1 ∧
      ∀ f : Form, f (lift x) = ∑ i ∈ T, w i * f (lift (p i)) := by
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨T,w,hw,hs,he⟩ := hx
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hs] at he
  have hl : lift x = ∑ i ∈ T, w i • lift (p i) := by
    rw [← he]
    funext j
    rw [Finset.sum_apply]
    cases j using Fin.cases with
    | zero => simp [lift,hs]
    | succ j =>
      have hm := map_sum (EuclideanSpace.projₗ (𝕜 := ℝ) (ι := Fin 3) j)
        (fun i => w i • p i) T
      have app (z : Point 3) : EuclideanSpace.projₗ j z = z j := rfl
      simpa only [lift,Fin.cons_succ,Pi.smul_apply,smul_eq_mul,map_smul,PiLp.smul_apply,
        app] using hm
  exact ⟨T,w,hw,hs,fun f => by rw [hl,map_sum]; simp only [map_smul,smul_eq_mul]⟩

private theorem survivor (hx : x ∈ convexHull ℝ (Set.range p)) :
    ∃ i, ∀ f : Form, (∀ j, 0 ≤ f (lift (p j))) → 0 < f (lift (p i)) → 0 < f (lift x) := by
  obtain ⟨T,w,hw,hs,he⟩ := combo hx
  have hp : ∃ i ∈ T, 0 < w i := by
    by_contra! h
    have z : ∑ i ∈ T, w i = 0 := Finset.sum_eq_zero fun i hi => le_antisymm (h i hi) (hw i hi)
    exact zero_ne_one (z.symm.trans hs)
  obtain ⟨i,hi,hp⟩ := hp
  refine ⟨i,fun f hf hfi => ?_⟩
  rw [he]
  exact Finset.sum_pos' (fun k hk => mul_nonneg (hw k hk) (hf k)) ⟨i,hi,mul_pos hp hfi⟩

private theorem extend_nonneg {f : Form} (hf : ∀ i, 0 ≤ f (lift (p i)))
    (hx : x ∈ convexHull ℝ (Set.range p)) : 0 ≤ f (lift x) := by
  obtain ⟨T,w,hw,_,he⟩ := combo hx
  rw [he]
  exact Finset.sum_nonneg (fun k hk => mul_nonneg (hw k hk) (hf k))

private theorem extend_zero {f g : Form} (hf : ∀ i, 0 ≤ f (lift (p i)))
    (hg : ∀ i, f (lift (p i)) = 0 → g (lift (p i)) = 0)
    (hx : x ∈ convexHull ℝ (Set.range p)) (hz : f (lift x) = 0) : g (lift x) = 0 := by
  obtain ⟨T,w,hw,_,he⟩ := combo hx
  rw [he] at hz ⊢
  have he' := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i hi => mul_nonneg (hw i hi) (hf i))).mp hz
  refine Finset.sum_eq_zero fun i hi => ?_
  rcases mul_eq_zero.mp (he' i hi) with h | h
  · exact mul_eq_zero.mpr (Or.inl h)
  · exact mul_eq_zero.mpr (Or.inr (hg i h))

/-- Every two points of the prism miss the same supporting side.
They may be vertices, other boundary points, or interior points. -/
theorem missed_side {x y : Point 3} (hx : x ∈ body) (hy : y ∈ body) :
    ∃ (a b : Fin 5) (s : ℝ), a ≠ b ∧
      (∀ i, 0 ≤ side a.val b.val s (lift (point i))) ∧
      0 < side a.val b.val s (lift x) ∧ 0 < side a.val b.val s (lift y) := by
  obtain ⟨i,hi⟩ := survivor hx
  obtain ⟨j,hj⟩ := survivor hy
  obtain ⟨a,b,w,hne,h0,h1,h2⟩ := avoid_two i.1 j.1
  let f := side a.val b.val (sign w)
  have hpos (l : Index) : 0 ≤ f (lift (point l)) := by
    rw [lift_point]
    unfold f
    rw [value]
    exact_mod_cast h0 l.1
  refine ⟨a,b,(sign w : ℝ),hne,hpos,hi f hpos ?_,hj f hpos ?_⟩
  · rw [lift_point]
    unfold f
    rw [value]
    exact_mod_cast h1
  · rw [lift_point]
    unfold f
    rw [value]
    exact_mod_cast h2

private theorem support_basis {n : ℕ} {P : Fin n → Point 3} (hp : convexHull ℝ (Set.range P) = body)
    {l : Fin n} {a b : Fin 5} {s : ℝ} (hne : a ≠ b)
    (hf : ∀ i, 0 ≤ side a.val b.val s (lift (P i)))
    (hpos : 0 < side a.val b.val s (lift (P l))) :
    pinnedSpan (homogenize P) l (side a.val b.val s) = ⊤ := by
  let F := side a.val b.val s
  let V := homogenize P
  by_contra htop
  obtain ⟨g,hg,hsub⟩ := (pinnedSpan V l F).exists_le_ker_of_lt_top
    (lt_top_iff_ne_top.mpr htop)
  have van (i) (hi : i = l ∨ F (lift (P i)) = 0) : g (lift (P i)) = 0 :=
    hsub (Submodule.subset_span ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩)
  have kill (i : Index) (hi : i.1 = a ∨ i.1 = b) : g (row i.1.val i.2.val) = 0 := by
    rw [← lift_point]
    refine extend_zero hf (fun i hz => van i (Or.inr hz)) ?_ ?_
    · rw [hp]
      exact subset_convexHull ℝ _ (Set.mem_range_self _)
    · rw [lift_point,value]
      rcases hi with h | h <;> simp [h]
  have A0 : g (lift (P l)) = 0 := van l (Or.inl rfl)
  have A1 : g (row a.val 0) = 0 := by simpa using kill (a,0) (Or.inl rfl)
  have A2 : g (row a.val 1) = 0 := by simpa using kill (a,1) (Or.inl rfl)
  have A3 : g (row b.val 0) = 0 := by simpa using kill (b,0) (Or.inr rfl)
  let M := mat (lift (P l)) (row a.val 0) (row a.val 1) (row b.val 0)
  have hn : M.det ≠ 0 := by
    have ne : (b.val:ℝ) ≠ a.val := by exact_mod_cast (fun h => hne (Fin.ext h.symm) : b.val ≠ a.val)
    have h : s * M.det ≠ 0 := by
      change s * det4 _ _ _ _ ≠ 0
      rw [side_det_at]
      exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr ne)) hpos.ne'
    exact (mul_ne_zero_iff.mp h).2
  apply hg
  apply LinearMap.ext
  intro x
  have he := cramer_evaluation M x g
  rw [Fin.sum_univ_four] at he
  have h0 : M 0 = lift (P l) := rfl
  have h1 : M 1 = row a.val 0 := rfl
  have h2 : M 2 = row a.val 1 := rfl
  have h3 : M 3 = row b.val 0 := rfl
  simp only [h0,h1,h2,h3,A0,A1,A2,A3,mul_zero,add_zero] at he
  exact (mul_eq_zero.mp he).resolve_left hn

/-- No ordering, even of a different generating list for this same
prism, satisfies the supporting endpoint condition. -/
theorem no_ends {n : ℕ} {P : Fin n → Point 3} (hp : convexHull ℝ (Set.range P) = body)
    {l u : Fin n} (hl : l.val = 0) (hu : u.val + 1 = n) : ¬ EndSigns (homogenize P) l u := by
  intro hs
  have hP (i) : P i ∈ body := hp ▸ (subset_convexHull ℝ (Set.range P) (Set.mem_range_self i))
  obtain ⟨a,b,s,hne,hf,hx,hy⟩ := missed_side (hP l) (hP u)
  have valid (i) := extend_nonneg hf (hP i)
  exact hs.pinned hl hu _ valid hx hy (support_basis hp hne valid hx)

/-- Additional redundant points do not yield a weak order either. -/
theorem no_weak_order {n : ℕ} (hn : 0 < n) {P : Fin n → Point 3}
    (hp : convexHull ℝ (Set.range P) = body) : ¬ WeakOrder (homogenize P) := by
  intro h
  exact no_ends hp (l := ⟨0,hn⟩) (u := ⟨n-1,by omega⟩) rfl (by change n-1+1 = n; omega)
    (h.endSigns (by decide : Odd 3) _ _)

/-- Four affinely independent points certify the full ambient dimension. -/
theorem full : affineSpan ℝ body = ⊤ := by
  let e : Fin 4 → Index := ![(2,0),(0,0),(0,1),(1,0)]
  let p := point ∘ e
  let M := Matrix.of (homogenize p)
  have hu : IsUnit M := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    have h : M = mat (row 2 0) (row 0 0) (row 0 1) (row 1 0) := by
      ext i j
      change homogenize (point ∘ e) i j = _
      rw [hom]
      fin_cases i <;> simp [e,mat]
    rw [h]
    change det4 _ _ _ _ ≠ 0
    rw [side_det]
    norm_num
  unfold body
  rw [affineSpan_convexHull]
  apply top_unique
  intro x _
  obtain ⟨c,hc⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hu
    (lift x)
  have hs : ∑ i, c i = 1 := by
    simpa only [Matrix.vecMul,dotProduct,M,homogenize,Matrix.of_apply,
      lift,Fin.cons_zero,mul_one] using congrFun hc 0
  have hx : ∑ i, c i • p i = x := by
    ext j
    have h := map_sum (EuclideanSpace.projₗ (𝕜 := ℝ) (ι := Fin 3) j)
      (fun i => c i • p i) Finset.univ
    have app (z : Point 3) : EuclideanSpace.projₗ j z = z j := rfl
    have hj : ∑ i, c i * p i j = x j := by
      simpa only [Matrix.vecMul,dotProduct,M,homogenize,Matrix.of_apply,lift,
        Fin.cons_succ] using congrFun hc j.succ
    simpa only [app, PiLp.smul_apply, smul_eq_mul, hj] using h
  have h := affineCombination_mem_affineSpan hs p
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hs,hx] at h
  exact affineSpan_mono ℝ (Set.range_comp_subset_range e point) h

theorem obstruction :
    ∃ P : Fin 10 → Point 3,
      affineSpan ℝ (convexHull ℝ (Set.range P)) = ⊤ ∧
      ∀ (n : ℕ) (_ : 0 < n) (Q : Fin n → Point 3),
        convexHull ℝ (Set.range Q) = convexHull ℝ (Set.range P) → ¬ WeakOrder (homogenize Q) := by
  let e : Fin 10 ≃ Index := (@finProdFinEquiv 5 2).symm
  have he : convexHull ℝ (Set.range (point ∘ e)) = body := by
    rw [Function.Surjective.range_comp e.surjective]
    rfl
  exact ⟨point ∘ e,he.symm ▸ full,fun _ hn _ h => no_weak_order hn (h.trans he)⟩

end Prism
end FixedXC.Spatial
