module

public import KhanSieve.Pass
public import KhanSieve.Thirteen
public import KhanSieve.Twelve
public import KhanSieve.Eleven
public import KhanSieve.Ten

/-! All 24 finite searches cover every path with the two closing conditions. -/
@[expose] public section
namespace MultiplicationBudget.KhanSieve
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

variable {D : Finset ℕ} {a b z x y u v r k n e m h t : ℕ}
variable {q : Four}

variable {p : Move}

theorem initial_pass (tr : Track D 3 e) (hn : 9 ≤ n) (hm : n ≤ 12)
    (p : Move) : Passed n 3 D e p := by
  rcases after_three tr with ⟨rfl,h0⟩|⟨rfl,h1⟩|⟨rfl,h2⟩|⟨rfl,h3⟩|⟨rfl,h4⟩|⟨rfl,h5⟩
  · refine ⟨_,shape0,2,h0,?_⟩
    interval_cases n
    · exact close_9_0
    · exact close_10_0
    · exact close_11_0
    · exact close_12_0
  · refine ⟨_,shape1,3,h1,?_⟩
    interval_cases n
    · exact close_9_1
    · exact close_10_1
    · exact close_11_1
    · exact close_12_1
  · refine ⟨_,shape2,4,h2,?_⟩
    interval_cases n
    · exact close_9_2
    · exact close_10_2
    · exact close_11_2
    · exact close_12_2
  · refine ⟨_,shape3,4,h3,?_⟩
    interval_cases n
    · exact close_9_3
    · exact close_10_3
    · exact close_11_3
    · exact close_12_3
  · refine ⟨_,shape4,5,h4,?_⟩
    interval_cases n
    · exact close_9_4
    · exact close_10_4
    · exact close_11_4
    · exact close_12_4
  · refine ⟨_,shape5,5,h5,?_⟩
    interval_cases n
    · exact close_9_5
    · exact close_10_5
    · exact close_11_5
    · exact close_12_5

theorem Path.passed (h : Path D k e p) (hn : 9 ≤ n) (hm : n ≤ 12)
    (hk : 3 ≤ k) (hu : k ≤ n) (he : e ≤ n+2)
    (hw : ∀ j ∈ D, window n k e j) : Passed n k D e p := by
  induction h with
  | start => omega
  | @step D k e a b z p h ok cap ih =>
    by_cases low : k+1 = 3
    · have tr := h.track.step ok
      rw [low] at tr ⊢
      exact initial_pass tr hn hm _
    have hv := ih (by omega) (by omega) (by omega) (fun _ => window.back h.track ok hw)
    exact hv.step hn hm (by omega) hu h.track ok cap he hw

theorem path_contradiction (h : Path D n e p) (last : Last D n e r a b z)
    (hn : 9 ≤ n) (hm : n ≤ 12) (hr : n^2+n ≤ r)
    (he : Closing D n e r p a b) : False := by
  have := last.total
  exact impossible h.track last hn hm hr he
    (h.passed hn hm (by omega) le_rfl (by omega) (final_window h.track last hn hr))

end
end MultiplicationBudget.KhanSieve
