import KSFinalHdSplit
import Mathlib.Data.Nat.Choose.Basic

namespace KSFinal
namespace HalfDensity

open Finset

open Module

def inc (n k : ℕ) := Nat.choose n ((n+k+1)/2)

theorem mid (n : ℕ) : inc n 0 = n.choose (n/2) :=
  Nat.choose_symm_of_eq_add (by omega)

theorem first_row (n : ℕ) : inc (n+1) 0 = inc n 0 + inc n 1 := by
  rw [mid n]
  unfold inc
  rw [show (n+1+0+1)/2 = n/2+1 by omega]
  exact Nat.choose_succ_succ' _ _

theorem next_row (n k : ℕ) : inc (n+1) (k+1) = inc n k + inc n (k+2) := by
  unfold inc
  rw [show (n+1+(k+1)+1)/2 = (n+k+1)/2+1 by omega,
      show (n+(k+2)+1)/2 = (n+k+1)/2+1 by omega]
  exact Nat.choose_succ_succ' _ _

variable {E : Type*} [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]

def Profile (T : Module.End ℚ E) (n a : ℕ) :=
  ∀ k : ℕ, finrank ℚ (LinearMap.ker (T^(k+1))) =
    finrank ℚ (LinearMap.ker (T^k)) + inc n k * a

omit [FiniteDimensional ℚ E] in
theorem zero_dim (A : Module.End ℚ E) : finrank ℚ (LinearMap.ker (A^0)) = 0 := by
  rw [pow_zero]
  change finrank ℚ (LinearMap.ker (LinearMap.id : E →ₗ[ℚ] E)) = 0
  rw [LinearMap.ker_id,finrank_bot]

omit [FiniteDimensional ℚ E] in
theorem nil_dim (k : ℕ) : finrank ℚ (LinearMap.ker ((0:Module.End ℚ E)^(k+1))) =
    finrank ℚ E := by
  rw [pow_succ,mul_zero]
  change finrank ℚ (LinearMap.ker (0 : E →ₗ[ℚ] E)) = _
  rw [LinearMap.ker_zero,finrank_top]

theorem stage_zero (E : Type*) [AddCommGroup E] [Module ℚ E]
    [FiniteDimensional ℚ E] : Profile (0 : Module.End ℚ E) 0 (finrank ℚ E) := by
  intro k
  cases k with
  | zero => rw [nil_dim,zero_dim]; simp [inc]
  | succ k =>
    have h : inc 0 (k+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [nil_dim,nil_dim,h,zero_mul,add_zero]

theorem extend {T : Module.End ℚ E} {n a : ℕ} (p : Profile T n a) :
    Profile (step T) (n+1) a := by
  intro k
  cases k with
  | zero =>
    rw [recurrence,first_row,add_mul]
    have p0 := p 0
    have p1 := p 1
    rw [zero_dim,zero_dim,zero_add,zero_add]
    rw [zero_dim,zero_add] at p0
    rw [p1,p0]
    omega
  | succ k =>
    rw [recurrence,recurrence,next_row,add_mul]
    have s := p k
    have t := p (k+2)
    rw [s,t]
    ac_rfl

omit [FiniteDimensional ℚ E] in
theorem central {T : Module.End ℚ E} {n a : ℕ} (p : Profile T n a) :
    finrank ℚ (LinearMap.ker T) = n.choose (n/2) * a := by
  have h := p 0
  rw [mid,zero_dim,zero_add,Nat.zero_add,pow_one] at h
  exact h

end HalfDensity
end KSFinal
