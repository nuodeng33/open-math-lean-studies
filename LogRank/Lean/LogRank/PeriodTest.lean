module

public import LogRank.PeriodMoment

/-! Dyadic trace control of any quadratic form on a unit vector. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {A B I J G X Y : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype G] [Fintype X] [Fintype Y] {p q k t n : ℕ}


def response (M : Matrix J J ℝ) (v : J → ℝ) := v ⬝ᵥ (M *ᵥ v)

def squareSize (M : Matrix J J ℝ) := ∑ i, ∑ j, M i j ^ 2

theorem size_nn (M : Matrix J J ℝ) : 0 ≤ squareSize M :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

variable {M : Matrix J J ℝ} {v : J → ℝ}

theorem size_trace (h : Mᵀ = M) : (M^2).trace = squareSize M := by
  have he : M^2 = M * Mᵀ := by rw [h,sq]
  rw [he]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply,squareSize,sq]

theorem response_sq (hv : en v ≤ 1) :
    (response M v)^2 ≤ en (M *ᵥ v) := by
  have he := Angle.cs v (M *ᵥ v)
  exact he.trans ((mul_le_mul_of_nonneg_right hv (en_nn _)).trans_eq (one_mul _))

theorem size_test (M : Matrix J J ℝ) (hv : en v ≤ 1) :
    en (M *ᵥ v) ≤ squareSize M := by
  rw [en_sum]
  apply sum_le_sum
  intro i _
  have he := Angle.cs (M i) v
  rw [← en,← en,en_sum (M i)] at he
  exact he.trans ((mul_le_mul_of_nonneg_left hv (sum_nonneg (fun _ _ => sq_nonneg _))).trans_eq
    (mul_one _))

theorem square_response (h : Mᵀ = M) (v : J → ℝ) :
    response (M^2) v = en (M *ᵥ v) := by
  rw [response,sq,← Matrix.mulVec_mulVec,adjoint,h]
  rfl

theorem dyadic (h : Mᵀ = M) (hv : en v ≤ 1) (k : ℕ) :
    |response M v|^(2^k) ≤ |response (M^(2^k)) v| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_mul,pow_mul]
    apply (pow_le_pow_left₀ (by positivity) ih 2).trans
    have hs : (M^(2^k))ᵀ = M^(2^k) := by rw [transpose_pow,h]
    rw [sq_abs,square_response hs,abs_of_nonneg (en_nn _)]
    exact response_sq hv

theorem trace_test (h : Mᵀ = M) (hv : en v ≤ 1) (k : ℕ) :
    |response M v|^(2*2^k) ≤ (M^(2*2^k)).trace := by
  rw [Nat.mul_comm 2 (2^k),pow_mul,pow_mul]
  have hs : (M^(2^k))ᵀ = M^(2^k) := by rw [transpose_pow,h]
  apply (pow_le_pow_left₀ (by positivity) (dyadic h hv k) 2).trans
  rw [sq_abs,size_trace hs]
  exact (response_sq hv).trans (size_test _ hv)

end LogRank.Periods
