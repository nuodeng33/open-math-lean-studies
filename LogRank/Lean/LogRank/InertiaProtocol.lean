module

public import LogRank.SpectralCorrection

/-! Deterministic communication and cardinality estimates for a
real symmetric Boolean matrix from its actual eigenvalue counts. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BinaryGrowth

open Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {g : X → X → Bool}

theorem inertia_rows (h : (bitMatrix g).IsHermitian) :
    Fintype.card (Set.range g) ≤
      (2^(1+minority h)*(1+(bitMatrix g).rank+minority h))^2 := by
  obtain ⟨L,a,hL,he⟩ := correction h
  exact (gram_count he).trans (Nat.pow_le_pow_left (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hL _)) (Nat.add_le_add_left hL _)) 2)

theorem inertia_bits (h : (bitMatrix g).IsHermitian) :
    Computes g (2*(1+minority h+height (1+(bitMatrix g).rank+minority h))+1) := by
  apply computes_row_count
  apply (inertia_rows h).trans
  rw [Nat.mul_comm 2,pow_mul,pow_add (2:ℕ) (1+_) (height _)]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (lt_two_height _).le) _

end LogRank.BinaryGrowth
