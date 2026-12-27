import JetWords.Seven
import JetWords.CaseV05.FromSlim
import JetWords.Regions.Window05

-- JetWords.CaseV05.RowsSupport.lean
section
namespace JetWords.CaseV05
open ChapterSixVolume JetWords.Seven
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

theorem table_correct : table sevenMode05Bint sevenMode05Scale sevenMode05rQ d := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · decide +kernel
  · decide +kernel

theorem calibrated (i : Fin 75) :
    entryOf (sevenCentralNormCenterQ sevenMode05RatInput sevenMode05ReferenceQ)
      (sevenCentralNormRowQ sevenMode05RatInput sevenMode05ReferenceQ) xs i := by
  fin_cases i <;> decide +kernel

theorem actual_rows_of_accepts (hp : accepts m xs sevenCubeOps sevenCubeEnds d = true) :
    SevenCentralRowsExact 4 sevenMode05Data := by
  intro v hv
  let x := sevenCentralRawInput sevenMode05Data (sevenWindowR (rects 4)) (sevenConeNormalizedPoint sevenMode05Data v)
  have hx (i : Fin 75) : x i.val =
      ((sevenCentralNormCenterQ sevenMode05RatInput sevenMode05ReferenceQ) i.val : ℝ) +
      ∑ j : Fin 74, ((sevenCentralNormRowQ sevenMode05RatInput sevenMode05ReferenceQ) i.val j : ℝ) * v j := by
    dsimp only [x]
    rw [sevenCentralNormalizedInput_eq]
    have hc := sevenCentralNormCenterQ_cast sevenMode05RatInput sevenMode05Breal sevenMode05ReferenceQ i.val
    rw [sevenMode05RatInput_real, sevenMode05Reference_exact] at hc
    rw [hc]
    refine congrArg (fun a : ℝ => _ + a) ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have ha := sevenCentralNormRowQ_cast sevenMode05RatInput sevenMode05Breal sevenMode05ReferenceQ i.val j
    rw [sevenMode05RatInput_real, sevenMode05Reference_exact] at ha
    rw [ha]
  have hx' := transfer (k := m.k) (xs := xs) (ops := sevenCubeOps)
    (ends := sevenCubeEnds) (M := d.matrix) (D := d.denominator) (R := d.radius)
    (c := (sevenCentralNormCenterQ sevenMode05RatInput sevenMode05ReferenceQ))
    (a := (sevenCentralNormRowQ sevenMode05RatInput sevenMode05ReferenceQ))
    (B := sevenMode05Bint) (den := sevenMode05Scale) (r := sevenMode05rQ)
    calibrated table_correct sevenCubeGraphTopological
    (by decide +kernel) (by decide +kernel) hp hv x hx
  exact hx'.1

#print axioms table_correct
#print axioms calibrated
#print axioms actual_rows_of_accepts
end
end JetWords.CaseV05
end
