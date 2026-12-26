import JetWords.CaseS00.Chart
import JetWords.CaseS01.Chart
import JetWords.CaseS02.Chart
import JetWords.CaseS03.Chart
import JetWords.CaseS04.Chart
import JetWords.CaseS05.Chart

namespace JetWords.Six
open ChapterSixVolume MultiplicationBudget

theorem allCentral : ∀ b : Fin 6, Central b := by
  intro b
  fin_cases b
  · exact CaseS00.exactChart
  · exact CaseS01.exactChart
  · exact CaseS02.exactChart
  · exact CaseS03.exactChart
  · exact CaseS04.exactChart
  · exact CaseS05.exactChart

/-- The entire regime where the third coefficient attains the scaling
maximum, including both endpoints of every original interval. -/
theorem gamma_dominant (x : Fin 31 → ℝ)
    (hg : sixCenteredInput x 29 ≠ 0)
    (hdom : sixSourceMax x = |sixCenteredInput x 29|^(2/3:ℝ)) :
    Computes (MultiplicationBudget.inputs ℝ) 6 (centeredPoly 32 x) :=
  central_cover allCentral x hg hdom

#print axioms allCentral
#print axioms gamma_dominant
end JetWords.Six
