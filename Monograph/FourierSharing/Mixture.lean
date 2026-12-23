module

public import DiscreteFourier.Main
public import Mathlib.Analysis.MeanInequalities

@[expose] public section
namespace MultiplicationBudget.FourierSharing
open FrequencyPacking DiscreteFourier Finset MeasureTheory
noncomputable section

open scoped BigOperators ComplexConjugate
variable {ι : Type} {U : Finset ι} {v : ι → ℂ} {z : ℂ} {w : ι → ℝ}

def mixed (x y : ℂ) := (x+y)/2

lemma norm_bound {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖mixed x y‖ ≤ 1 := by
  rw [mixed,norm_div]
  norm_num
  linarith only [hx,hy,norm_add_le x y]

lemma gain {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖mixed x y‖^2 ≤ (1+(x*conj y).re)/2 := by
  have xs := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have ys := pow_le_pow_left₀ (norm_nonneg _) hy 2
  rw [mixed,norm_div,div_pow,Complex.norm_ofNat]
  simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,
    Complex.add_im,Complex.mul_re,Complex.conj_re,Complex.conj_im] at ys xs ⊢
  linarith only [xs,ys]

def weighted (U : Finset ι) (w : ι → ℝ) (v : ι → ℂ) := ∑ i ∈ U, (w i:ℂ)*v i

lemma mean_square (pos : ∀ i ∈ U, 0 ≤ w i) (total : ∑ i ∈ U, w i = 1)
    (disk : ∀ i ∈ U, ‖v i‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    (∑ i ∈ U, w i*‖mixed (v i) z‖^2) ≤ (1+‖weighted U w v‖)/2 := by
  have eq : (weighted U w v * conj z).re =
      ∑ i ∈ U, w i*(v i * conj z).re := by
    rw [weighted,Finset.sum_mul,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have le : (weighted U w v * conj z).re ≤ ‖weighted U w v‖ :=
    (Complex.re_le_norm _).trans (by
      rw [norm_mul,RCLike.norm_conj]
      exact mul_le_of_le_one_right (norm_nonneg _) hz)
  apply le_trans (Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (gain (disk _ hi) hz) (pos _ hi))
  simp only [←mul_div_assoc,mul_add,mul_one,←Finset.sum_div,Finset.sum_add_distrib,
    total,←eq]
  linarith only [le]

end
end MultiplicationBudget.FourierSharing
