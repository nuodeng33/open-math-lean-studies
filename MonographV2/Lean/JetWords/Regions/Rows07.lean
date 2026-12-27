import JetWords.Seven
import JetWords.CaseV07.FromSlim
import JetWords.Regions.Window07

-- JetWords.CaseV07.RowsSupport.lean
section
namespace JetWords.CaseV07
open ChapterSixVolume JetWords.Seven
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

theorem table_correct : table sevenMode07Bint sevenMode07Scale sevenMode07rQ d := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · decide +kernel
  · decide +kernel

theorem calibrated (i : Fin 75) :
    entryOf (sevenCentralNormCenterQ sevenMode07RatInput sevenMode07ReferenceQ)
      (sevenCentralNormRowQ sevenMode07RatInput sevenMode07ReferenceQ) xs i := by
  fin_cases i <;> decide +kernel

theorem actual_rows_of_accepts (hp : accepts m xs sevenCubeOps sevenCubeEnds d = true) :
    SevenCentralRowsExact 6 sevenMode07Data := by
  intro v hv
  let x := sevenCentralRawInput sevenMode07Data (sevenWindowR (rects 6)) (sevenConeNormalizedPoint sevenMode07Data v)
  have hx (i : Fin 75) : x i.val =
      ((sevenCentralNormCenterQ sevenMode07RatInput sevenMode07ReferenceQ) i.val : ℝ) +
      ∑ j : Fin 74, ((sevenCentralNormRowQ sevenMode07RatInput sevenMode07ReferenceQ) i.val j : ℝ) * v j := by
    dsimp only [x]
    rw [sevenCentralNormalizedInput_eq]
    have hc := sevenCentralNormCenterQ_cast sevenMode07RatInput sevenMode07Breal sevenMode07ReferenceQ i.val
    rw [sevenMode07RatInput_real, sevenMode07Reference_exact] at hc
    rw [hc]
    refine congrArg (fun a : ℝ => _ + a) ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have ha := sevenCentralNormRowQ_cast sevenMode07RatInput sevenMode07Breal sevenMode07ReferenceQ i.val j
    rw [sevenMode07RatInput_real, sevenMode07Reference_exact] at ha
    rw [ha]
  have hx' := transfer (k := m.k) (xs := xs) (ops := sevenCubeOps)
    (ends := sevenCubeEnds) (M := d.matrix) (D := d.denominator) (R := d.radius)
    (c := (sevenCentralNormCenterQ sevenMode07RatInput sevenMode07ReferenceQ))
    (a := (sevenCentralNormRowQ sevenMode07RatInput sevenMode07ReferenceQ))
    (B := sevenMode07Bint) (den := sevenMode07Scale) (r := sevenMode07rQ)
    calibrated table_correct sevenCubeGraphTopological
    (by decide +kernel) (by decide +kernel) hp hv x hx
  exact hx'.1

#print axioms table_correct
#print axioms calibrated
#print axioms actual_rows_of_accepts
end
end JetWords.CaseV07
end
