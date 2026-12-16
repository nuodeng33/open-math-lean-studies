import O44Tail
import O44Delete
import Mathlib.MeasureTheory.Integral.Pi

/-! # O44: exact upper bound on the loss of each equilateral trial row.
Only a two-coordinate second moment is needed after conditioning on
the stored feature. The atom at zero contributes exactly zero. -/

open IntegralAscent.MAIS.O47 MeasureTheory Set Matrix
open scoped Interval

namespace O44
noncomputable section

variable {S : ℝ}

private theorem two_moment (h0 : 0 ≤ S) (h1 : S ≤ 1)
    (j l : Fin 4) (hne : j ≠ l) :
    (∫ y, ((y j + y l)/2)^2 ∂dataLaw 4 S) =
      (1-S)/6 + (1-S)^2/8 := by
  letI : Fact (0 ≤ S) := ⟨h0⟩
  letI : Fact (S ≤ 1) := ⟨h1⟩
  let M (a r : Fin 4) (t : ℝ) := if r = a then t else 1
  let f (r : Fin 4) (t : ℝ) := M j r t * M l r t
  have hm (x : Fin 4 → ℝ) : ∏ r, f r (x r) = x j * x l := by
    simp only [f, Finset.prod_mul_distrib]
    simp [M]
  have hm' (r : Fin 4) : (∫ t, f r t ∂coordLaw S) =
      M j r ((1-S)/2) * M l r ((1-S)/2) := by
    by_cases hr : r = j
    · subst r; simp [f, M, hne, coordLaw_mean h0 h1]
    by_cases hr' : r = l
    · subst r; simp [f, M, hr, coordLaw_mean h0 h1]
    simp [f, M, hr, hr']
  have hc : (∫ y, y j * y l ∂dataLaw 4 S) = ((1-S)/2)^2 := by
    have H := integral_fintype_prod_eq_prod (E := fun _ : Fin 4 => ℝ)
      (μ := fun _ => coordLaw S) f
    simp_rw [hm, hm'] at H
    rw [Finset.prod_mul_distrib] at H
    simpa [dataLaw, M, sq] using H
  have hs (i : Fin 4) : (∫ y, (y i)^2 ∂dataLaw 4 S) = (1-S)/3 := by
    rw [integral_dataLaw_eval h0 h1 (g := fun t => t^2) (by fun_prop) i,
      integral_coordLaw h0 h1 (by fun_prop), integral_pow]
    norm_num; ring
  have he (y : Fin 4 → ℝ) : ((y j + y l)/2)^2 =
      (y j ^ 2 + y l ^ 2 + 2 * (y j * y l)) / 4 := by ring
  simp_rw [he]
  rw [integral_div, integral_add (integrable_dataLaw h0 h1 (by fun_prop))
    (integrable_dataLaw h0 h1 (by fun_prop)), integral_add
      (integrable_dataLaw h0 h1 (by fun_prop)) (integrable_dataLaw h0 h1 (by fun_prop)),
      integral_const_mul, hc, hs, hs]
  ring

private theorem stored_scalar (h0 : 0 ≤ S) (h1 : S ≤ 1) {b : ℝ} (hb : 0 ≤ b) :
    (∫ t, (t - max (t-b) 0)^2 ∂coordLaw S) ≤ (1-S) * b^2 := by
  rw [integral_coordLaw h0 h1 (by fun_prop), max_eq_right (by linarith : (0:ℝ)-b ≤ 0)]
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h1)
  have h : (∫ t in (0:ℝ)..1, (t - max (t-b) 0)^2) ≤ ∫ _ in (0:ℝ)..1, b^2 := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _) (continuous_const.intervalIntegrable _ _)
      (fun t ht => ?_)
    rcases le_total t b with he|he
    · rw [max_eq_right (sub_nonpos.mpr he), sub_zero]
      exact pow_le_pow_left₀ ht.1 he 2
    · rw [max_eq_left (sub_nonneg.mpr he)]
      exact le_of_eq (by ring)
  simpa using h

theorem stored_row (h0 : 0 ≤ S) (h1 : S ≤ 1)
    (i : Fin 5) (j l : Fin 4) (hne : j ≠ l) :
    (∫ x, (x i - max (x i - (x (i.succAbove j) + x (i.succAbove l))/2) 0)^2 ∂dataLaw 5 S) ≤
      (1-S)^2/6 + (1-S)^3/8 := by
  letI : Fact (0 ≤ S) := ⟨h0⟩
  letI : Fact (S ≤ 1) := ⟨h1⟩
  letI : IsProbabilityMeasure (dataLaw 4 S) := by unfold dataLaw; infer_instance
  let f (x : Fin 5 → ℝ) := (x i - max (x i - (x (i.succAbove j) + x (i.succAbove l))/2) 0)^2
  obtain ⟨hi, he⟩ := splitLaw h0 h1 i (f := f) (by unfold f; fun_prop)
  change (∫ x, f x ∂dataLaw 5 S) ≤ _
  rw [he, integral_prod_symm _ hi]
  calc
    _ ≤ ∫ y, (1-S) * ((y j + y l)/2)^2 ∂dataLaw 4 S := by
      apply integral_mono_ae hi.integral_prod_right (integrable_dataLaw h0 h1 (by fun_prop))
      filter_upwards [dataLaw_ae_cube 4 S] with y hy
      simp only [part, f, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      exact stored_scalar h0 h1 (by linarith [(mem_univ_pi.mp hy j).1,(mem_univ_pi.mp hy l).1])
    _ = _ := by rw [integral_const_mul, two_moment h0 h1 j l hne]; ring

end
end O44

#print axioms O44.stored_row
