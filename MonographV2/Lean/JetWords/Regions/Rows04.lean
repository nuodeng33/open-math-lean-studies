import JetWords.Seven
import JetWords.CaseV04.FromSlim
import JetWords.Regions.Window04

-- JetWords.CaseV04.RowsSupport.lean
section
namespace JetWords.CaseV04
open ChapterSixVolume JetWords.Seven
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

theorem table_correct : table sevenMode04Bint sevenMode04Scale sevenMode04rQ d := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · decide +kernel
  · decide +kernel

theorem calibrated (i : Fin 75) :
    entryOf (sevenCentralNormCenterQ sevenMode04RatInput sevenMode04ReferenceQ)
      (sevenCentralNormRowQ sevenMode04RatInput sevenMode04ReferenceQ) xs i := by
  fin_cases i <;> decide +kernel

theorem actual_rows_of_accepts (hp : accepts m xs sevenCubeOps sevenCubeEnds d = true) :
    SevenCentralRowsExact 3 sevenMode04Data := by
  intro v hv
  let x := sevenCentralRawInput sevenMode04Data (sevenWindowR (rects 3)) (sevenConeNormalizedPoint sevenMode04Data v)
  have hx (i : Fin 75) : x i.val =
      ((sevenCentralNormCenterQ sevenMode04RatInput sevenMode04ReferenceQ) i.val : ℝ) +
      ∑ j : Fin 74, ((sevenCentralNormRowQ sevenMode04RatInput sevenMode04ReferenceQ) i.val j : ℝ) * v j := by
    dsimp only [x]
    rw [sevenCentralNormalizedInput_eq]
    have hc := sevenCentralNormCenterQ_cast sevenMode04RatInput sevenMode04Breal sevenMode04ReferenceQ i.val
    rw [sevenMode04RatInput_real, sevenMode04Reference_exact] at hc
    rw [hc]
    refine congrArg (fun a : ℝ => _ + a) ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have ha := sevenCentralNormRowQ_cast sevenMode04RatInput sevenMode04Breal sevenMode04ReferenceQ i.val j
    rw [sevenMode04RatInput_real, sevenMode04Reference_exact] at ha
    rw [ha]
  have hx' := transfer (k := m.k) (xs := xs) (ops := sevenCubeOps)
    (ends := sevenCubeEnds) (M := d.matrix) (D := d.denominator) (R := d.radius)
    (c := (sevenCentralNormCenterQ sevenMode04RatInput sevenMode04ReferenceQ))
    (a := (sevenCentralNormRowQ sevenMode04RatInput sevenMode04ReferenceQ))
    (B := sevenMode04Bint) (den := sevenMode04Scale) (r := sevenMode04rQ)
    calibrated table_correct sevenCubeGraphTopological
    (by decide +kernel) (by decide +kernel) hp hv x hx
  exact hx'.1

#print axioms table_correct
#print axioms calibrated
#print axioms actual_rows_of_accepts
end
end JetWords.CaseV04
end
