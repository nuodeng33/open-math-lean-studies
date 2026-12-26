import Ch6Upper.Ch6SevenFlagAccount

/-! Keep the actual sequence of ordered input degrees and fresh pivots fixed.
The accounting estimate below holds for the very trail given as input. -/
namespace MF25.SevenFlag
open Polynomial MultiplicationBudget
open BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

variable {K : Type} [Field K] [CharZero K] {V : Space K} {s : State}

theorem ActualTrail.same_path_budget (tr : ActualTrail V s) :
    ∃ T : Finset K, Defined (generated T) V ∧
      T.card + min s.loss 8 + s.path.length ≤ s.path.length ^ 2 ∧
      (8 ≤ s.loss ∨ s ∈ states s.path.length) := by
  induction tr with
  | start =>
    exact ⟨∅, inputs_defined _, by simp [MF25.SevenFlag.start], Or.inr (by decide +kernel)⟩
  | @step W prev f g v u old data ih =>
    obtain ⟨T, df, pay, live⟩ := ih
    let n := prev.path.length
    let t := addEdge prev f.natDegree g.natDegree (f*g-v).natDegree
    have len : t.path.length = n + 1 := by simp [t, addEdge, n]
    have mono : prev.loss ≤ t.loss := by simp [t, addEdge]
    change ∃ U : Finset K, Defined (generated U) (adjoin W (f*g)) ∧
      U.card + min t.loss 8 + t.path.length ≤ t.path.length ^ 2 ∧
      (8 ≤ t.loss ∨ t ∈ states t.path.length)
    rw [len]
    change T.card + min prev.loss 8 + n ≤ n ^ 2 at pay
    rcases live with bad | good
    · have hc : prev.old.card = n + 2 := old.card
      obtain ⟨U, hU, dU⟩ := pay_fee_ch6 data.left data.right old.pivots
        data.correction df hc old.fixed.1 rfl data.monic data.normalized data.degree
        data.rows data.span_eq
      rw [min_eq_right bad] at pay
      exact ⟨U, dU, by rw [min_eq_right (bad.trans mono)]; nlinarith, Or.inl (bad.trans mono)⟩
    · obtain ⟨U, hU, dU⟩ := actual_flag_payment old (n := n) rfl good df data
      let cost := gateLoss prev.old f.natDegree g.natDegree (f*g-v).natDegree
      change U.card + cost ≤ T.card + 2*n at hU
      have loss : t.loss = prev.loss + cost := rfl
      have bound : U.card + min t.loss 8 + (n + 1) ≤ (n + 1) ^ 2 := by
        have step : U.card + min t.loss 8 ≤ T.card + min prev.loss 8 + 2*n := by omega
        nlinarith
      refine ⟨U, dU, bound, ?_⟩
      by_cases high : 8 ≤ t.loss
      · exact Or.inl high
      · exact Or.inr (old.next_in_states good data (by change t.loss ≤ 7; omega))

theorem ActualTrail.independent_path (tr : ActualTrail V s) (hlen : s.path.length ≤ 7)
    {p : K[X]} (hp : p ∈ V) (hd : p.natDegree = 44)
    (hi : AlgebraicIndependent ℚ (fun j : Fin 45 => p.coeff j.val)) :
    s.path = onlyPath ∧ s.loss = 6 := by
  obtain ⟨T, df, pay, live⟩ := tr.same_path_budget
  have cnt := actual_readout_low df tr.pivots hp hd hi
  have hcard := tr.card
  have len : s.path.length = 7 := by
    by_contra ne
    have hle : s.path.length ≤ 6 := by omega
    have sq := Nat.pow_le_pow_left hle 2
    norm_num at sq
    omega
  rw [len] at hcard pay live
  have hlt : s.loss < 8 := by omega
  have hs := live.resolve_left (not_le.mpr hlt)
  rw [min_eq_left hlt.le] at pay
  have hn : p ≠ 0 := by intro h; rw [h, natDegree_zero] at hd; omega
  have hd' : 44 ∈ s.old := hd ▸ tr.pivots.mem hp hn
  have hterm : 44 + s.loss + high s.old 44 ≤ 50 := by omega
  exact (only_survivor hs hd' (by decide) hterm).2

#print axioms ActualTrail.same_path_budget
#print axioms ActualTrail.independent_path
end
end MF25.SevenFlag
