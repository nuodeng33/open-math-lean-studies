module

public import Connections.GeneralChain
public import Connections.FiniteWindows

/-! Initial values of both degree boundaries, for the exact-degree
convention including the nonzero constant stratum. -/

public section

namespace MultiplicationBudget.AlgebraicBoundary
open Polynomial
noncomputable section

theorem linear_bound (m : ℕ) : m+1 ≤ d m := by
  apply (d_greatest m).2
  apply of_exact
  intro p _ hp
  refine ⟨m,le_rfl,?_⟩
  have h := GeneralChain.prepare (p := p) (n := 0) (d := m+1) (by omega)
    (fun _ mem => Computes.finish (mem _ hp.le))
  simpa using h

private theorem equal_at {m r : ℕ} (lo : r ≤ d m) (hi : D m ≤ r) :
    d m = r ∧ D m = r :=
  ⟨le_antisymm ((d_le_D m).trans hi) lo, le_antisymm hi (lo.trans (d_le_D m))⟩

theorem zero_gate : d 0 = 1 ∧ D 0 = 1 :=
  equal_at (linear_bound 0) (le_pow (D_greatest 0).1)

theorem one_gate : d 1 = 2 ∧ D 1 = 2 :=
  equal_at (linear_bound 1) (le_pow (D_greatest 1).1)

theorem two_gates : d 2 = 4 ∧ D 2 = 4 :=
  equal_at (GeneralChain.real_bound (k := 1) (by decide)) (le_pow (D_greatest 2).1)

theorem three_gates : d 3 = 8 ∧ D 3 = 8 :=
  equal_at (GeneralChain.real_bound (k := 2) (by decide)) (le_pow (D_greatest 3).1)

theorem four_gates : d 4 = 12 ∧ D 4 = 12 :=
  equal_at (GeneralChain.real_bound (k := 3) (by decide)) FiveUpper.four_algebraic_le

theorem gaps_through_five {m : ℕ} (h : m ≤ 5) : gap m = 0 := by
  have p : d m = D m := by
    interval_cases m
    · exact zero_gate.1.trans zero_gate.2.symm
    · exact one_gate.1.trans one_gate.2.symm
    · exact two_gates.1.trans two_gates.2.symm
    · exact three_gates.1.trans three_gates.2.symm
    · exact four_gates.1.trans four_gates.2.symm
    · exact OneHole.d_five.trans OneHole.D_five.symm
  have := d_add_gap m
  omega

end
end MultiplicationBudget.AlgebraicBoundary
