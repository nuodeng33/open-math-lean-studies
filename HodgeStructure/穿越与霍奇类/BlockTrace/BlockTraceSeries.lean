import BlockTraceLinear
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Positivity

noncomputable section
namespace BlockTrace

open Polynomial
variable {K : Type*} [Field K] [CharZero K]

def coord (x : K[X]) := x*(2+x)

def approx (q : ℕ → K) (n : ℕ) : K[X] := ∑ i ∈ Finset.range n, C (q i)*(coord X)^i

theorem adjust (P : K[X]) (n : ℕ) :
    ∃ c : K, ∃ T : K[X],
      P = (1+X) * C c * (2+X)^n + X*T := by
  let c := P.coeff 0 / 2^n
  have h : X ∣ P - (1+X) * C c * (2+X)^n := by
    rw [X_dvd_iff,← constantCoeff_apply]
    rw [map_sub,map_mul,map_mul,map_add,map_one,map_pow,map_add,map_ofNat]
    simp only [constantCoeff_apply,coeff_X_zero,coeff_C_zero,add_zero,one_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (show (2:K)^n ≠ 0 by positivity)).symm
  obtain ⟨T,hT⟩ := h
  exact ⟨c,T,by rw [← hT]; ring⟩

omit [CharZero K] in
theorem next_coeff (q : ℕ → K) (n : ℕ) (c : K) :
    approx (Function.update q n c) (n+1) = approx q n + C c*(coord X)^n := by
  rw [approx,Finset.sum_range_succ,Function.update_self,approx]
  refine congrArg (· + C c * (coord X)^n) (Finset.sum_congr rfl ?_)
  exact fun i hi => by rw [Function.update_of_ne (Finset.mem_range.mp hi).ne]

theorem expansion (P : K[X]) (n : ℕ) :
    ∃ (q : ℕ → K) (T : K[X]), P = (1+X)*approx q n + X^n*T := by
  induction n with
  | zero => exact ⟨fun _ => 0,P,by simp [approx]⟩
  | succ n ih =>
    obtain ⟨q,A,hA⟩ := ih
    obtain ⟨c,T,hT⟩ := adjust A n
    refine ⟨Function.update q n c,T,?_⟩
    rw [hA,hT,next_coeff,coord,mul_pow]
    ring

end BlockTrace
