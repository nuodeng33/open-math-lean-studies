import JetWords.CaseS06.Chart
import JetWords.CaseS07.Chart
import JetWords.CaseS08.Chart
import JetWords.CaseS09.Chart
import JetWords.CaseS10.Chart
import JetWords.CaseS11.Chart
import JetWords.CaseS12.Chart
import JetWords.CaseS13.Chart
import JetWords.CaseS14.Chart
import JetWords.CaseS15.Chart
namespace JetWords.Six
open ChapterSixVolume MultiplicationBudget

theorem allOuter : ∀ b : Fin 10, Outer b := by
  intro b
  fin_cases b
  · exact CaseS06.exactChart
  · exact CaseS07.exactChart
  · exact CaseS08.exactChart
  · exact CaseS09.exactChart
  · exact CaseS10.exactChart
  · exact CaseS11.exactChart
  · exact CaseS12.exactChart
  · exact CaseS13.exactChart
  · exact CaseS14.exactChart
  · exact CaseS15.exactChart

theorem q_dominant (x : Fin 31 → ℝ)
    (hg : sixCenteredInput x 29 ≠ 0)
    (hdom : sixSourceMax x = Real.sqrt |sixSourceQ (sixCenteredInput x)
      (sixCenteredInput x 30/16) (sixCenteredInput x 29)|/57) :
    Computes (MultiplicationBudget.inputs ℝ) 6 (centeredPoly 32 x) :=
  outer_cover allOuter x hg hdom

#print axioms allOuter
#print axioms q_dominant
end JetWords.Six
