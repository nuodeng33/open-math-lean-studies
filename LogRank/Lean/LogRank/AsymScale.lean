module

public import LogRank.AsymRoom

/-! Allocate the rank budget between the number of steps and the base of the selection. -/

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

/-- m is the bit length used for one dilation. a sets the first log budget. -/
theorem capacity_of_lengths (hn : 1 ≤ n) (ha : n ≤ a) (hm : 1 ≤ m) (ha' : a ≤ m*n)
    (hs : 2*n+2 ≤ 2^m) :
    ∃ k b, Capacity n k (2^(512*m)) b ∧ 2^a ≤ b ∧ b ≤ 2^(512*(a+m)) := by
  let k := (a-1)/m+1
  have hk : 1 ≤ k := Nat.succ_pos _
  have hlo : a ≤ m*k := by
    unfold k
    have hx := Nat.mod_lt (a-1) hm
    have hy := Nat.mod_add_div (a-1) m
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hhi : m*k ≤ a+m := by
    unfold k
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mod_add_div (a-1) m
    omega
  have hk' : k ≤ n := by
    have hh : (a-1)/m < n := (Nat.div_lt_iff_lt_mul hm).mpr (by
      rw [Nat.mul_comm]
      omega)
    exact hh
  have hw : (2*n+2)^64 ≤ 2^(512*m) := by
    apply (Nat.pow_le_pow_left hs 64).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₀ : 2^(64*(2*n+4)) ≤ (2^(512*m))^k := by
    rw [← pow_mul,mul_assoc]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨k,_,⟨hk,hk',hw,rfl,h₀⟩,?_,?_⟩
  · rw [← pow_mul,mul_assoc]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [← pow_mul,mul_assoc]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end LogRank.Asym
