module

public import LogRank.PeriodWalk

/-! Frobenius control of the remaining Fourier modes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {A B I J G X Y : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype G] [Fintype X] [Fintype Y] {p q k t n : ℕ}

variable [AddCommGroup G]
variable {χ : I → G → ℝ} {H : AddSubgroup G} {S U : Finset G}

theorem size_short {M : Matrix J J ℝ} (h : Contractive M) :
    squareSize M ≤ (Fintype.card J:ℝ) := by
  have he (j : J) : ∑ i, M i j ^ 2 ≤ 1 := by
    have hh := h (Pi.single j 1)
    rw [test,Matrix.mulVec_single_one,← en,en_sum] at hh
    simpa only [Matrix.col_apply,single_dotProduct,Pi.single_eq_same,one_mul] using hh
  unfold squareSize
  rw [sum_comm]
  simpa only [sum_const,nsmul_eq_mul,card_univ,mul_one] using
    sum_le_sum (s := univ) (fun j _ => he j)

def remainder (U : Finset G) (H : AddSubgroup G) (F : G → Matrix J J ℝ)
    (n : ℕ) (x : G) := walk U n F x - smooth (points H) (walk U n F) x

omit [Fintype J] in
theorem entry_bill [Nonempty I] (hG : Spread.Binary G) (h : Signs χ)
    (hb : Balanced χ H U) (F : G → Matrix J J ℝ) (n : ℕ) (a b : J) :
    ∑ x, (remainder U H F n x a b)^2 ≤
      ((1:ℝ)/2)^(2*n) * ∑ x, (F x a b)^2 := by
  have ht := sum_le_sum (s := univ) (fun i _ => walk_error hG h hb F n a b i)
  rw [← Finset.mul_sum,energy_formula h,energy_formula h,mul_left_comm] at ht
  exact le_of_mul_le_mul_left ht (by positivity : (0:ℝ) < Fintype.card I)

theorem mean_bill [Nonempty I] (hG : Spread.Binary G) (h : Signs χ)
    (hb : Balanced χ H U) {F : G → Matrix J J ℝ} (hf : ∀ y, Contractive (F y)) (n : ℕ) :
    avg univ (fun x => squareSize (remainder U H F n x)) ≤
      ((1:ℝ)/2)^(2*n) * Fintype.card J := by
  have ht : avg univ (fun x => squareSize (F x)) ≤ (Fintype.card J:ℝ) :=
    avg_le univ_nonempty fun x _ => size_short (hf x)
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ ((1:ℝ)/2)^(2*n)))
  simp only [squareSize,avg_sum,Finset.mul_sum]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  simp only [avg,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (entry_bill hG h hb F n a b) (Nat.cast_nonneg _)

end LogRank.Periods
