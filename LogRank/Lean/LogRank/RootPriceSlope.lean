module

public import LogRank.RootPriceSpectrum

/-! A scalar cubic tangent summed in the new basis. No inverse on the nullspace. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootPrice

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairLaw
variable {t c s ε δ l : ℝ}

variable [Fintype I] {a d : I → ℝ} {M : Matrix I I ℝ}

theorem one_row (W : StatePick.View M) (ht : 0 ≤ t) (ha : ∀ i, 0 ≤ a i)
    (i : I) (he : M i i = a i ^ 3 * d i) :
    3*t*(∑ j, (W.O i j)^2 * roots W j ^ 2) ≤
      2*(a i ^ 2 * d i) + t^3*a i ^ 2 := by
  rcases (ha i).eq_or_lt with hi|hi
  · have hz : M i i = 0 := by rw [he,← hi]; ring
    rw [flat_zero W hz,← hi]
    simp
  apply le_of_mul_le_mul_left _ hi
  calc
    _ = ∑ j, (W.O i j)^2 * (3*(t*a i)*roots W j^2) := by
      rw [mul_sum,mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j, (W.O i j)^2 * (2*roots W j^3 + (t*a i)^3) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (tangent (mul_nonneg ht hi.le) (roots_nn W j)) (sq_nonneg _)
    _ = 2*M i i + (∑ j, (W.O i j)^2)*(t*a i)^3 := by
      rw [← diagonal_eq W i,mul_sum,sum_mul,← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by rw [row_sq,he]; ring

theorem slope (W : StatePick.View M) (ht : 0 ≤ t) (ha : ∀ i, 0 ≤ a i)
    (he : ∀ i, M i i = a i ^ 3 * d i) :
    3*t*budget (roots W) ≤ 2*(∑ i, a i ^ 2 * d i) + t^3*budget a := by
  have hh := sum_le_sum (s := univ) (fun i _ => one_row W ht ha i (he i))
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_comm] at hh
  simp_rw [← sum_mul,col_sq,one_mul] at hh
  exact hh

theorem drops (W : StatePick.View M) (ht : 0 < t) (ha : ∀ i, 0 ≤ a i)
    (he : ∀ i, M i i = a i ^ 3 * d i)
    (hd : (∑ i, a i ^ 2 * d i) ≤ t^3*budget a) :
    budget (roots W) ≤ t^2*budget a := by
  apply le_of_mul_le_mul_left _ ht
  linarith only [slope W ht.le ha he,hd]

end LogRank.RootPrice
