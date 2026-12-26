module

public import PolygonXC.Stability
public import PolygonXC.LowerChain
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-! A dictionary for a whole interval of tangent lines.
Only the sample points strictly inside the interval require the chain bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace PolygonXC.Dictionary

variable {n k r : ℕ} {a b C : ℝ} {t : Fin n → ℝ}

def sweep (t : Fin n → ℝ) (u : ℝ) (i : Fin n) :=
  (t i - u)^2 / (mass (t i) * mass u)

theorem sweep_bounds (t : Fin n → ℝ) (u : ℝ) (i : Fin n) :
    0 ≤ sweep t u i ∧ sweep t u i ≤ 1 := by
  unfold sweep
  have hp := mul_pos (mass_pos (t i)) (mass_pos u)
  refine ⟨div_nonneg (sq_nonneg _) hp.le,(div_le_one hp).mpr ?_⟩
  unfold mass
  linarith only [sq_nonneg (1 + t i * u)]

private def outside (x y : ℝ) : Fin 3 → ℝ := ![(x-y)^2,x-y,1]
private def coeff (x y : ℝ) : Fin 3 → ℝ := ![1,2*(x-y),(x-y)^2]

private theorem outside_nn {x y : ℝ} (h : y ≤ x) (k : Fin 3) : 0 ≤ outside x y k := by
  fin_cases k
  · exact sq_nonneg _
  · exact sub_nonneg.mpr h
  · exact zero_le_one

private theorem coeff_nn {x y : ℝ} (h : y ≤ x) (k : Fin 3) : 0 ≤ coeff x y k := by
  fin_cases k
  · exact zero_le_one
  · exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr h)
  · exact sq_nonneg _

private lemma mul_append {s l : ℕ} (x y : Fin s → ℝ) (z w : Fin l → ℝ) :
    ∑ a, Fin.append x z a * Fin.append y w a =
      (∑ i, x i * y i) + ∑ j, z j * w j := by
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]

private theorem append_nn {s l : ℕ} {x : Fin s → ℝ} {y : Fin l → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) : ∀ i, 0 ≤ Fin.append x y i := by
  intro i
  cases i using Fin.addCases with
  | left a => rw [Fin.append_left]; exact hx a
  | right b => rw [Fin.append_right]; exact hy b

def interior (t : Fin n → ℝ) (a b : ℝ) :=
  Finset.univ.filter (fun i => a < t i ∧ t i < b)

private theorem strip_width (ht : StrictMono t) (hC : 0 < C) (hc : ChainBound C)
    (hk : (interior t a b).card ≤ k) (hr : C * Real.sqrt k + 6 ≤ r) :
    Width (fun i (u : Set.Icc a b) => (t i - u.val)^2) r := by
  classical
  let F := interior t a b
  let e := F.orderIsoOfFin rfl
  let z := fun i => t (e i)
  have hm : StrictMono z := fun _ _ h => ht (e.strictMono h)
  obtain ⟨s,hs,V,hV,h⟩ := hc F.card z (fun i => z i ^ 2) (parabola_chain hm)
  have hc' : s + (3 + 3) ≤ r := by
    have h₀ := Real.sqrt_le_sqrt (show (F.card : ℝ) ≤ k by exact_mod_cast hk)
    have h₁ : (s : ℝ) + 6 ≤ r := by linarith only [hs,mul_le_mul_of_nonneg_left h₀ hC.le,hr]
    exact_mod_cast h₁
  apply Width.pad _ hc'
  let U : Fin n → Fin (s + (3+3)) → ℝ := fun i =>
    if hi : i ∈ F then Fin.append (V (e.symm ⟨i,hi⟩)) 0
    else if t i ≤ a then Fin.append 0 (Fin.append (outside a (t i)) 0)
    else Fin.append 0 (Fin.append 0 (outside (t i) b))
  refine ⟨U,?_,?_⟩
  · intro i
    dsimp only [U]
    split
    · exact append_nn (hV _) (fun _ => le_rfl)
    · next hi =>
      split
      · next ha => exact append_nn (fun _ => le_rfl) (append_nn (outside_nn ha) (fun _ => le_rfl))
      · next ha =>
        have hb : b ≤ t i := le_of_not_gt (fun hb =>
          hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_not_ge ha,hb⟩))
        exact append_nn (fun _ => le_rfl) (append_nn (fun _ => le_rfl) (outside_nn hb))
  intro u
  have he (i) : lineVal z (fun i => z i ^ 2) i (2*u.val,u.val^2) = (z i-u.val)^2 := by
    simp only [lineVal]
    ring
  let l : Lines z (fun i => z i ^ 2) :=
    ⟨(2*u.val,u.val^2),fun i => (sq_nonneg _).trans_eq (he i).symm⟩
  obtain ⟨c,hc₀,hc₁⟩ := h l
  refine ⟨Fin.append c (Fin.append (coeff u.val a) (coeff b u.val)),
    append_nn hc₀ (append_nn (coeff_nn u.property.1) (coeff_nn u.property.2)),?_⟩
  intro i
  dsimp only [U]
  split
  · next hi =>
    rw [mul_append]
    simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
    rw [← hc₁]
    change _ = lineVal z _ _ (2*u.val,u.val^2)
    rw [he]
    simp [z]
  · split <;> rw [mul_append,mul_append] <;>
      simp [Fin.sum_univ_three,outside,coeff] <;> ring

theorem sweep_dictionary [NeZero n] (ht : StrictMono t) (hC : 0 < C) (hc : ChainBound C)
    (hk : (interior t a b).card ≤ k) (hr : C * Real.sqrt k + 6 ≤ r) :
    ∃ D : Dict n r, ∀ u ∈ Set.Icc a b, sweep t u ∈ strategy D := by
  let A := fun i (u : Set.Icc a b) => sweep t u i
  have hw : Width A r := by
    obtain ⟨U,hU,h⟩ := strip_width ht hC hc hk hr
    refine ⟨fun i z => U i z / mass (t i),fun i z => div_nonneg (hU _ _) (mass_pos _).le,?_⟩
    intro u
    obtain ⟨c,hc₀,hc₁⟩ := h u
    refine ⟨fun z => c z / mass u.val,fun z => div_nonneg (hc₀ _) (mass_pos _).le,?_⟩
    intro i
    change (t i - u.val)^2 / _ = _
    dsimp only at hc₁
    rw [hc₁ i,div_eq_mul_inv,Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => by dsimp only; rw [div_mul_div_comm,div_eq_mul_inv]
  obtain ⟨D,y,he⟩ := normalized (A := A) (fun i u => (sweep_bounds t u.val i).2.trans (by norm_num)) hw
  exact ⟨D,fun u hu => ⟨y ⟨u,hu⟩,he ⟨u,hu⟩⟩⟩

end PolygonXC.Dictionary
