import JetWords.Six
import SixQBoxChecks
namespace JetWords.Six
open ChapterSixVolume MultiplicationBudget
noncomputable section
set_option maxHeartbeats 1500000

def Outer (b : Fin 10) : Prop :=
  ∀ (x : Fin 31 → ℝ) (sig : ℤ), sixCenteredInput x 29 ≠ 0 →
    sixSourceMax x = Real.sqrt |sixSourceQ (sixCenteredInput x)
      (sixCenteredInput x 30/16) (sixCenteredInput x 29)|/57 →
    (sig = -1 ∨ sig = 1) →
    (let u := sixCenteredInput x
     let a := sixSourceShiftSlots u (u 30/16) (u 29)
     let dd := Real.sqrt |a 25|
     a 25 = (sig:ℝ)*dd^2 ∧ sixOuterContains b sig (|a 27|/dd) (a 28/dd^2)) →
    Computes (MultiplicationBudget.inputs ℝ) 6 (centeredPoly 32 x)

theorem outerGraph (sig : ℤ) :
    GraphTopological (sixQFamilyOps sig) ∧ fits 38 (sixQFamilyOps sig) = true ∧
    (sixQFamilyEnds sig).size = 12 := by
  unfold sixQFamilyOps sixQFamilyEnds
  by_cases hs : sig = -1
  · rw [ite_eq_left hs,ite_eq_left hs]
    exact ⟨sixOuterMinus_topological,by decide +kernel,by decide +kernel⟩
  · rw [ite_eq_right hs,ite_eq_right hs]
    exact ⟨sixOuterPlus_topological,by decide +kernel,by decide +kernel⟩

theorem make_outer (b : Fin 10) (z : SixBoxAffine) (xs : Array Input) {k : ℕ}
    (hc : SixQBoxChecks z b) (hm : Calibrated k z xs)
    (ha : accepts ⟨38,k⟩ xs (sixQFamilyOps (sixQBoxSign b))
      (sixQFamilyEnds (sixQBoxSign b)) (table z) = true) :
    Outer b := by
  obtain ⟨hg,hn,he⟩ := outerGraph (sixQBoxSign b)
  have rows := row_proof hm hg hn he ha
  intro x sig hx hd hs hr
  exact sixQ_checked_chart z b hc x sig hx hd hs hr rows

theorem outer_cover (charts : ∀ i : Fin 10, Outer i) (x : Fin 31 → ℝ)
    (hg : sixCenteredInput x 29 ≠ 0)
    (hdom : sixSourceMax x = Real.sqrt |sixSourceQ (sixCenteredInput x)
      (sixCenteredInput x 30/16) (sixCenteredInput x 29)|/57) :
    Computes (MultiplicationBudget.inputs ℝ) 6 (centeredPoly 32 x) :=
  sixSource_q_all_charts charts x hg hdom

#print axioms make_outer
#print axioms outer_cover
end
end JetWords.Six
