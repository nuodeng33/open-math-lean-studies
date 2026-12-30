module

public import LogRank.AsymBase
public import LogRank.StatePickResult
public import LogRank.BlendInfimum

/-! Charge the repeated coordinate dilations to the long side only. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Asym

open Finset Real
open scoped Classical
open LogRankConjecture
variable {X Y Z : Type} {a b c d j k m n p q r s t u v B C : ℕ} {f : X → Y → Bool}

open Matrix Jet Rounds Compression Grade Blend
set_option exponentiation.threshold 10000

/-- n counts successive norm reductions. k controls the per-step scale v. -/
structure Capacity (n k v b : ℕ) : Prop where
  pos : 1 ≤ k
  small : k ≤ n
  scale : (2*n+2)^64 ≤ v
  power : b = v^k
  room : 2^(64*(2*n+4)) ≤ b

namespace Capacity
variable (h : Capacity n k v b)
include h

theorem base : (2*k+2)^64 ≤ v :=
  (Nat.pow_le_pow_left (by have := h.small; omega) _).trans h.scale

theorem support : Support b n :=
  ⟨budget_base h.pos h.base h.power,h.room⟩

theorem two : 2 ≤ b := le_trans (by decide) h.support.big

theorem one : 1 ≤ v :=
  le_trans (Nat.one_le_pow _ _ (by omega)) h.scale

theorem larger : b ≤ v^n :=
  h.power.le.trans (Nat.pow_le_pow_right h.one h.small)

theorem length : lastLength n k + lastLength n k + 1 ≤ b := by
  have ha := h.small
  have hk : 4^n*k ≤ 2^(3*n) := by
    rw [show 3*n = 2*n+n by omega,pow_add,pow_mul]
    exact Nat.mul_le_mul_left (4^n) (ha.trans Nat.lt_two_pow_self.le)
  rw [length_eq]
  have hl : 2^(3*n+2) ≤ b := (Nat.pow_le_pow_right (by decide) (by omega)).trans h.room
  rw [pow_add] at hl
  have := Nat.one_le_pow (3*n) 2 (by decide)
  omega

theorem count : 2*k*n ≤ b := by
  have hk := h.small
  have h₁ : 2*k ≤ 2^(n+1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (hk.trans Nat.lt_two_pow_self.le)
  have h₂ := Nat.mul_le_mul h₁ (show n ≤ 2^n from Nat.lt_two_pow_self.le)
  rw [← pow_add] at h₂
  exact h₂.trans ((Nat.pow_le_pow_right (by decide) (by omega)).trans h.room)

theorem letters :
    (n+1+stepCost n*(2*k*n))*((8*k)^n*k) ≤ v^n := by
  have hk := h.small
  apply le_trans _ (budget_grade (h.pos.trans hk) h.scale rfl)
  exact Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk))) _)
    (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hk) _) hk)

theorem radius : allowance b v n ≤ ((v^n:ℕ):ℝ)^1150 := by
  have hv : (1:ℝ) ≤ v := by exact_mod_cast h.one
  have hh : (b:ℝ) ≤ (v:ℝ)^n := by exact_mod_cast h.larger
  rw [allowance,Nat.cast_pow,← pow_mul,Nat.mul_comm 65 n,pow_mul]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 1026)
    (by positivity)).trans (by
      rw [← pow_add]
      exact pow_le_pow_right₀ (one_le_pow₀ hv) (by decide))

end Capacity

end LogRank.Asym
