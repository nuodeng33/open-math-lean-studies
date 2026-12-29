module

public import LogRank.SubtableSquare

/-! Exact reduction to a modest saving over one input length per rank. The saving itself is not assumed as a theorem. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Subtable

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


def OneLength : Prop :=
  ∃ A p : ℕ, ∀ r : ℕ, ∃ c ≤ A*height r^p, Saves r c

theorem claim_iff_one_length : Claim ↔ OneLength := by
  rw [claim_iff_polyCost]
  constructor
  · rintro ⟨A,p,h⟩
    refine ⟨A,p,fun r => ⟨_,le_rfl,?_⟩⟩
    intro g hg
    have ht := (h _ _ g).cost_le
    rw [matrix_eq] at hg
    rw [hg] at ht
    exact Nat.add_le_add_right ht _
  rintro ⟨A,p,h⟩
  refine ⟨3*A,p,fun X Y _ _ f => (computes_iff _).mpr ?_⟩
  obtain ⟨c,hc,hg⟩ := h (commMatrix f).rank
  have ht := transfer f hg
  rw [matrix_eq] at hc
  rw [mul_assoc]
  omega

end LogRank.Subtable
