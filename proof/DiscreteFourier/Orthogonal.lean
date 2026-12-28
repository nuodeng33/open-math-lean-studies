module

public import DiscreteFourier.Sampling
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
namespace MultiplicationBudget.DiscreteFourier
open FrequencyPacking Finset MeasureTheory
noncomputable section

open scoped BigOperators ComplexConjugate NNRat
variable {A B : Type} [Fintype A] [Fintype B] {x : A → ℤ} {y : B → ℤ}
    {f g : ℝ → ℂ}
open Real

lemma integral_average {R : Type*} [RCLike R] (v : A → ℝ → R)
    (hv : ∀ i, Continuous (v i)) (a b : ℝ) :
    (∫ t in Set.Icc a b, 𝔼 i, v i t) = 𝔼 i, ∫ t in Set.Icc a b, v i t := by
  simp only [Fintype.expect_eq_sum_div_card]
  rw [integral_div,integral_finsetSum _ (fun i _ => (hv i).integrableOn_Icc)]

lemma integral_tone (k : ℤ) :
    (∫ t in Set.Icc (0:ℝ) 1, tone k t) = if k = 0 then 1 else 0 := by
  by_cases eq : k = 0
  · simp [eq,tone_zero]
  let c := (k:ℂ)*(2*π*Complex.I)
  have ne : c ≠ 0 := mul_ne_zero (by exact_mod_cast eq)
    (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast pi_ne_zero)) Complex.I_ne_zero)
  have repr (t : ℝ) : tone k t = Complex.exp (c * t) := by
    unfold tone phase c
    congr 1
    push_cast
    ring
  simp_rw [repr]
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le zero_le_one,
    integral_exp_mul_complex ne,ite_eq_right eq]
  simp [c,Complex.exp_int_mul_two_pi_mul_I]

def atom (x : A → ℤ) (a : ℤ) := 𝔼 i, if x i = a then (1:ℝ) else 0

lemma average_real (w : A → ℝ) : ((𝔼 i, w i:ℝ):ℂ) = 𝔼 i, (w i:ℂ) := by
  simp only [Fintype.expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_natCast]

theorem inversion (x : A → ℤ) (a : ℤ) :
    (∫ t in Set.Icc (0:ℝ) 1, fourier x t*tone (-a) t) = (atom x a:ℂ) := by
  simp only [fourier,Finset.expect_mul,←tone_add]
  rw [integral_average (fun i => tone (x i + -a)) (fun _ => tone_continuous ..),atom,average_real]
  simp [integral_tone,←sub_eq_add_neg,sub_eq_zero]
  apply Finset.expect_congr rfl
  intro i _
  split <;> simp

theorem origin (x : A → ℤ) :
    (∫ t in Set.Icc (0:ℝ) 1, fourier x t) = (atom x 0:ℂ) := by
  simpa only [neg_zero,tone_zero,mul_one] using inversion x 0

end
end MultiplicationBudget.DiscreteFourier
