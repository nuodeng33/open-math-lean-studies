module
public import RollingFourier.SupportCount

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset WeightedSinc DiscreteFourier OriginalOuter MeasureTheory
open scoped BigOperators
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A]

/-- Re-index the actual retained positions as their finite subtype.
The empirical weighted Fourier law is exactly the same as the uniform
law on these retained positions, including repeated pivot values.
This enables use of the existing uniform-sample TerminalTree interface
without approximating the rolling law. -/
theorem retained_fourier_uniform (S : Finset A) (x : A → ℤ) (t : ℝ) :
    WeightedSinc.fourier (retainedWeight S) x t =
      WeightedSinc.fourier (prefixWeight : S → ℝ) (fun i : S => x i.val) t := by
  classical
  unfold WeightedSinc.fourier retainedWeight prefixWeight
  simp only [Fintype.card_coe]
  simp_rw [apply_ite Complex.ofReal,Complex.ofReal_zero,ite_mul,zero_mul]
  rw [← sum_filter]
  rw [show univ.filter (fun i => i ∈ S) = S from by ext i; simp]
  rw [← sum_coe_sort]

omit [DecidableEq A] in
lemma prefix_fourier_uniform (x : A → ℤ) (t : ℝ) :
    WeightedSinc.fourier (prefixWeight : A → ℝ) x t = DiscreteFourier.fourier x t := by
  unfold WeightedSinc.fourier prefixWeight DiscreteFourier.fourier
  rw [Fintype.expect_eq_sum_div_card]
  simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast,← mul_sum]
  ring

/-- Uniformly represented retained law inherits the rolling Fourier
max-convolution bound for every integer atom, without requiring
independence of the accepted positions themselves. -/
theorem retained_uniform_convolution (S : Finset A) (x : A → ℤ) (H : ℕ) (a : ℤ) :
    DiscreteFourier.atom (DiscreteFourier.samples (fun i : S => x i.val) H) a ≤
      ∫ t in Set.Icc (0:ℝ) 1, ‖WeightedSinc.fourier (retainedWeight S) x t‖^H := by
  have h := DiscreteFourier.convolution_bound (fun i : S => x i.val) H a
  simp_rw [← prefix_fourier_uniform,← retained_fourier_uniform] at h
  exact h

end
end MultiplicationBudget.RollingFourier
