module
public import Ch6Upper.Plane56Record
public import Ch6Upper.Plane56LargeReadout
public import Hist56.Canonical

@[expose] public section

/-! The checked trace uses precisely the recorded order and input pivots of
the original tilted chart 56. The canonical parameter recovery theorem
also enforces the original guard and zero constant operand slots. -/
namespace Ch6Upper.Plane56.QuarticLine
open Polynomial MultiplicationBudget JetWords.LowPlane
open MF25.ChapterSix.Quartic MF25.ChapterSix.HistoryJets
open MF25.ChapterSix.PhysicalWord MF25.ChapterSix.RealHistory
open StructureCompetition.IsolatedGaps
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

theorem trace_label :
    Word.gates.reverse = originalWord (.inr .t56) := rfl

theorem trace_lift {p : ℝ[X]} (hp : Centered p)
    (ht : Word.Trace (inputs ℝ) Word.gates p) :
    ∃ v : Params, ZeroSlots 8 v ∧ Tilt56.output v = p ∧ originalGuard (.inr .t56) v := by
  have hd : p.natDegree < 57 := Nat.lt_succ_of_le hp.1
  have hw := ht.physical_word hd (by rw [hp.2.1]; exact one_ne_zero)
  rw [trace_label] at hw
  obtain ⟨v,hz,he,hg⟩ := canonical_target_of_history (.inr .t56) _ hw
  have me : make (fun i : Fin 57 => p.coeff i.val) = p := make_inv hd
  rw [me] at he
  exact ⟨v,hz,he,hg⟩

theorem trace_on_line {x : Base} {a : ℝ}
    (ht : Word.Trace (inputs ℝ) Word.gates (sectionPoly x a)) :
    pair x a ∈ rawTilted := by
  obtain ⟨v,_,he,_⟩ := trace_lift (centered x a) ht
  refine ⟨.t56,v,?_,?_⟩
  · change MF25.ChapterSix.HistoryJets.normalized (Tilt56.output v)
    rw [he]
    exact (centered x a).2
  · change project (Tilt56.output v) = _
    rw [he,projection]

#print axioms trace_label
#print axioms trace_lift
#print axioms trace_on_line
end
end Ch6Upper.Plane56.QuarticLine
