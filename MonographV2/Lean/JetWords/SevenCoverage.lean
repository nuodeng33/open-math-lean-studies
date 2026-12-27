import JetWords.Regions.Checked00
import JetWords.Regions.Checked01
import JetWords.Regions.Checked02
import JetWords.Regions.Checked03
import JetWords.Regions.Checked04
import JetWords.Regions.Checked05
import JetWords.Regions.Checked06
import JetWords.Regions.Checked07
import JetWords.Regions.Checked08
import JetWords.Regions.Checked09
import JetWords.Regions.Checked10
import JetWords.Regions.Link14
import JetWords.Regions.SevenUnit
namespace JetWords.Seven
open MeasureTheory Set MultiplicationBudget ChapterSixVolume
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 4500000

theorem actual_boxes (i : Fin 10) : SevenCentralCheckedBox i := by
  fin_cases i
  · exact CaseV01.actual_box
  · exact CaseV02.actual_box
  · exact CaseV03.actual_box
  · exact CaseV04.actual_box
  · exact CaseV05.actual_box
  · exact CaseV06.actual_box
  · exact CaseV07.actual_box
  · exact CaseV08.actual_box
  · exact CaseV09.actual_box
  · exact CaseV10.actual_box

theorem original_cube_measurable :
    ∃ S : Set (Fin 43 → ℝ), MeasurableSet S ∧
      (982722/1000000 : ℝ) < ((cubeLaw (Fin 43)) S).toReal ∧
      (∀ y ∈ S, Computes (inputs ℝ) 7
        (sevenRawMonomial (sevenOriginalCoefficients y))) :=
  originalSeven_volume_from_certificates CaseV00.actual_rows actual_boxes

theorem original_cube :
    (982722/1000000 : ℝ) <
      ((cubeLaw (Fin 43)) {y | Computes (inputs ℝ) 7
        (sevenRawMonomial (sevenOriginalCoefficients y))}).toReal :=
  originalSeven_outer_volume_from_certificates CaseV00.actual_rows actual_boxes

theorem seven_all_scales (L : ℝ) (hL : 0 < L) :
    (982722/1000000 : ℝ) < (coverageFraction 44 7 (centeredRowsBox 44 L)).toReal := by
  obtain ⟨_, hS, hc, hs⟩ := original_cube_measurable
  exact full_volume_from_successes hS hc hs L hL

#print axioms seven_all_scales
#print axioms actual_boxes
#print axioms original_cube_measurable
#print axioms original_cube
end
end JetWords.Seven
