module

public import FourierSharing.Reserve

@[expose] public section
namespace MultiplicationBudget.FourierSharing
open FrequencyPacking DiscreteFourier Finset MeasureTheory
noncomputable section

open scoped BigOperators ComplexConjugate
variable {ι : Type} {U : Finset ι} {v : ι → ℂ} {z : ℂ} {w : ι → ℝ}
variable [DecidableEq ι] {h : ι → ℝ} {l : ι → ℕ} {j : ι} {q : ℕ}

theorem pointwise (pos : ∀ i ∈ U, 0 ≤ w i) (total : ∑ i ∈ U, w i = 1)
    (disk : ∀ i ∈ U, ‖v i‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (member : j ∈ U) (fit : ∀ i ∈ U, 16*q*w i+(2*l i:ℕ)+(if i=j then 2 else 0) ≤ h i) :
    (∏ i ∈ U, ‖mixed (v i) z‖^h i) ≤
      ‖weighted U w v‖^(2*q)*envelope U l v z + (1/2:ℝ)^q*‖mixed (v j) z‖^2 := by
  have ep := envelope_pos U l v z
  have eb := envelope_bound disk hz l
  have le := shared pos total disk hz q
  apply (split_product pos disk hz member fit).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le ep)
    (sq_nonneg ‖mixed (v j) z‖)).trans
  rw [add_mul,add_mul]
  apply add_le_add
  · exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by positivity) (norm_bound (disk _ member) hz))
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) eb) (by positivity)

def bundle (U : Finset ι) (l : ι → ℕ) (v : ι → ℝ → ℂ) (z : ℝ → ℂ) (t : ℝ) :=
  envelope U l (fun i => v i t) (z t)

omit [DecidableEq ι] in
theorem bundle_representation {v : ι → ℝ → ℂ} {z : ℝ → ℂ}
    (hu : ∀ i ∈ U, Spectral (v i)) (hz : Spectral z) (l : ι → ℕ) :
    Spectral (fun t => (bundle U l v z t : ℂ)) := by
  have hp (i) (hi : i ∈ U) :=
    (((hu i hi).mix hz).square).pow (l i)
  unfold bundle envelope
  simp only [Complex.ofReal_prod]
  apply spectral_product U (fun i t => ((‖mixed (v i t) (z t)‖^(2*l i):ℝ):ℂ))
  intro i hi
  simp_rw [pow_mul,Complex.ofReal_pow]
  simpa only [mixed,Complex.ofReal_pow] using hp _ hi

end
end MultiplicationBudget.FourierSharing
