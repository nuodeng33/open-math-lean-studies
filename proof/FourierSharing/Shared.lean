module

public import FourierSharing.Mixture

@[expose] public section
namespace MultiplicationBudget.FourierSharing
open FrequencyPacking DiscreteFourier Finset MeasureTheory
noncomputable section

open scoped BigOperators ComplexConjugate
variable {ι : Type} {U : Finset ι} {v : ι → ℂ} {z : ℂ} {w : ι → ℝ}

lemma high {x : ℝ} (left : 1/2 ≤ x) (right : x ≤ 1) :
    ((1+x)/2)^4 ≤ x := by
  have pos : 0 ≤ x := by linarith
  have lb : 0 ≤ x^3 + 5*x^2 + 11*x - 1 := by
    linarith only [left,pow_nonneg pos 3,sq_nonneg x]
  linarith only [mul_nonneg (sub_nonneg.mpr right) lb]

lemma amplify {x : ℝ} (pos : 0 ≤ x) (top : x ≤ 1) (q : ℕ) :
    ((1+x)/2)^(8*q) ≤ x^(2*q)+(1/2:ℝ)^q := by
  by_cases large : 1/2 ≤ x
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [show 8*q = 4*(2*q) by omega,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (high large top) _
  apply le_add_of_nonneg_of_le (by positivity)
  rw [pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  exact (pow_le_pow_left₀ (by positivity) (by linarith : (1+x)/2 ≤ 3/4) 8).trans (by norm_num)

lemma disk_sum (pos : ∀ i ∈ U, 0 ≤ w i) (total : ∑ i ∈ U, w i = 1)
    (disk : ∀ i ∈ U, ‖v i‖ ≤ 1) :
    ‖weighted U w v‖ ≤ 1 := by
  apply (norm_sum_le ..).trans
  refine le_trans ?_ total.le
  apply sum_le_sum
  intro i hi
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pos i hi)]
  exact mul_le_of_le_one_right (pos i hi) (disk i hi)

lemma combine_power (x u : ℝ) (px : 0 ≤ x) (q : ℕ) :
    x^(16*(q:ℝ)*u) = ((x^2)^u)^(8*q) := by
  rw [←Real.rpow_mul_natCast (by positivity),
    ←Real.rpow_natCast_mul px]
  congr 1
  push_cast
  ring

theorem shared (pos : ∀ i ∈ U, 0 ≤ w i) (total : ∑ i ∈ U, w i = 1)
    (disk : ∀ i ∈ U, ‖v i‖ ≤ 1) (hz : ‖z‖ ≤ 1) (q : ℕ) :
    (∏ i ∈ U, ‖mixed (v i) z‖^(16*(q:ℝ)*w i)) ≤ ‖weighted U w v‖^(2*q)+(1/2:ℝ)^q := by
  have am := Real.geom_mean_le_arith_mean_weighted U w
    (fun i => ‖mixed (v i) z‖^2) pos total (fun _ _ => sq_nonneg _)
  have le := am.trans (mean_square pos total disk hz)
  simp_rw [fun i => combine_power ‖mixed (v i) z‖ (w i) (norm_nonneg _) q,Finset.prod_pow]
  exact (pow_le_pow_left₀ (Finset.prod_nonneg (fun _ _ => by positivity)) le _).trans
    (amplify (norm_nonneg _) (disk_sum pos total disk) q)

end
end MultiplicationBudget.FourierSharing
