module

public import KhanBounds.Barriers

@[expose] public section
namespace MultiplicationBudget.KhanBounds
open Polynomial BudgetAsymptotics.Circuit ReverseBounds
noncomputable section

open AlgebraicBoundary

variable {m r b : ℕ}

/-- The upper degree estimate, including unrestricted intermediate degrees,
in the hand-proof range of KHAN-SIEVE §2. -/
theorem independent_lt (hm : 14 ≤ m) (hit : IndependentPoint b m r) : r < m*(m-1) := by
  cases m with
  | zero => omega
  | succ n =>
    rw [Nat.add_sub_cancel,show (n+1)*n = n^2+n by ring]
    by_contra! high
    obtain ⟨_,_,_,_,_,tr,last⟩ := necessary hit (by omega) high
    exact last.contradiction tr (by omega) high

theorem noIdentity_lt (hm : 14 ≤ m) (h : NoIdentity m r) : r < m*(m-1) :=
  independent_lt hm (point_of_noIdentity h)

theorem rational_obstruction (hm : 14 ≤ m) (hr : m*(m-1) ≤ r) :
    ∃ q : MvPolynomial (Fin (r+1)) ℚ, q ≠ 0 ∧
      ∀ v ∈ exactOutputs m r, MvPolynomial.aeval v q = 0 := by
  by_contra! h
  apply hr.not_gt
  apply noIdentity_lt hm
  intro q vanish
  by_contra bad
  obtain ⟨v,hv,hq⟩ := h q bad
  exact hq (vanish _ hv)

theorem algebraic_lt (hm : 14 ≤ m) : D m < m*(m-1) :=
  noIdentity_lt hm (D_greatest m).1

theorem real_lt (hm : 14 ≤ m) : d m < m*(m-1) :=
  (d_le_D m).trans_lt (algebraic_lt hm)

end
end MultiplicationBudget.KhanBounds
