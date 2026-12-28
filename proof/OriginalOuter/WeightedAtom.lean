module

public import WeightedSinc.Main
public import DiscreteFourier.Main

@[expose] public section
namespace MultiplicationBudget.OriginalOuter
open Finset MeasureTheory DiscreteFourier
noncomputable section
open scoped ComplexConjugate

variable {A B : Type} [Fintype A] [Fintype B]

def atom (w : A → ℝ) (x : A → ℤ) (a : ℤ) : ℝ :=
  ∑ i, if x i = a then w i else 0

def prodWeight (w : A → ℝ) (v : B → ℝ) (p : A × B) : ℝ := w p.1*v p.2

lemma prodWeight_total (w : A → ℝ) (v : B → ℝ) (hw : ∑ i, w i = 1) (hv : ∑ j, v j = 1) :
    ∑ p : A × B, prodWeight w v p = 1 := by
  unfold prodWeight
  rw [Fintype.sum_prod_type]
  simp_rw [← mul_sum,hv,mul_one]
  exact hw

lemma weighted_fourier_add (w : A → ℝ) (v : B → ℝ) (x : A → ℤ) (y : B → ℤ) (t : ℝ) :
    WeightedSinc.fourier (prodWeight w v) (fun p => x p.1+y p.2) t =
      WeightedSinc.fourier w x t * WeightedSinc.fourier v y t := by
  unfold WeightedSinc.fourier prodWeight
  rw [Fintype.sum_prod_type,sum_mul]
  simp_rw [tone_add,Complex.ofReal_mul,mul_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  ring

lemma weighted_fourier_neg (w : A → ℝ) (x : A → ℤ) (t : ℝ) :
    WeightedSinc.fourier w (fun i => -x i) t = conj (WeightedSinc.fourier w x t) := by
  simp only [WeightedSinc.fourier,tone_neg,map_sum,map_mul,Complex.conj_ofReal]

lemma weighted_inversion (w : A → ℝ) (x : A → ℤ) (a : ℤ) :
    (∫ t in Set.Icc (0:ℝ) 1, WeightedSinc.fourier w x t*tone (-a) t) = (atom w x a:ℂ) := by
  simp only [WeightedSinc.fourier,sum_mul,mul_assoc,← tone_add]
  rw [integral_finsetSum univ (f:=fun i t => (w i:ℂ)*tone (x i + -a) t)
    (fun i _ => (continuous_const.mul (tone_continuous _)).integrableOn_Icc)]
  simp_rw [integral_const_mul,integral_tone]
  unfold atom
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro i hi
  by_cases h : x i = a
  · simp [h]
  · simp [h,← sub_eq_add_neg,sub_eq_zero]

/-- Exact weighted Parseval/maximum-atom bound for an actual real-weighted
finite law. The law may be the product of a uniform and an irrational-log law. -/
theorem weighted_parseval_bound (w : A → ℝ) (x : A → ℤ) (b : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = 1)
    (cap : ∀ a, atom w x a ≤ b) :
    (∫ t in Set.Icc (0:ℝ) 1, ‖WeightedSinc.fourier w x t‖^2) ≤ b := by
  have h : (∫ t in Set.Icc (0:ℝ) 1, ‖WeightedSinc.fourier w x t‖^2) =
      ∑ i, w i*atom w x (x i) := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    simp_rw [square_identity,← weighted_fourier_neg,← weighted_fourier_add]
    have hn := weighted_inversion (prodWeight w w) (fun p => x p.1 + -x p.2) 0
    simp only [neg_zero,tone_zero,mul_one] at hn
    rw [hn]
    unfold atom prodWeight
    apply congrArg Complex.ofReal
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i hi
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    by_cases eq : x i = x j
    · simp [eq]
    · simp [eq,Ne.symm eq,← sub_eq_add_neg,sub_eq_zero]
  rw [h]
  calc
    _ ≤ ∑ i, w i*b := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (cap (x i)) (hw i)
    _ = _ := by rw [← sum_mul,hm,one_mul]

end
end MultiplicationBudget.OriginalOuter
