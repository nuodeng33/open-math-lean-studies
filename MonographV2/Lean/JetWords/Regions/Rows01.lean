import JetWords.Seven
import JetWords.CaseV01.Data
import JetWords.Regions.Window01

-- JetWords.CaseV01.RowsSupport.lean
section
namespace JetWords.CaseV01
open ChapterSixVolume JetWords.Seven
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

theorem table_correct : table sevenMode01Bint sevenMode01Scale sevenMode01rQ d := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · decide +kernel
  · decide +kernel

theorem calibrated (i : Fin 75) :
    entryOf (sevenCentralNormCenterQ sevenMode01RatInput sevenMode01ReferenceQ)
      (sevenCentralNormRowQ sevenMode01RatInput sevenMode01ReferenceQ) xs i := by
  fin_cases i <;> decide +kernel

theorem actual_rows_of_accepts (hp : accepts m xs sevenCubeOps sevenCubeEnds d = true) :
    SevenCentralRowsExact 0 sevenMode01Data := by
  intro v hv
  let x := sevenCentralRawInput sevenMode01Data (sevenWindowR (rects 0)) (sevenConeNormalizedPoint sevenMode01Data v)
  have hx (i : Fin 75) : x i.val =
      ((sevenCentralNormCenterQ sevenMode01RatInput sevenMode01ReferenceQ) i.val : ℝ) +
      ∑ j : Fin 74, ((sevenCentralNormRowQ sevenMode01RatInput sevenMode01ReferenceQ) i.val j : ℝ) * v j := by
    dsimp only [x]
    rw [sevenCentralNormalizedInput_eq]
    have hc := sevenCentralNormCenterQ_cast sevenMode01RatInput sevenMode01Breal sevenMode01ReferenceQ i.val
    rw [sevenMode01RatInput_real, sevenMode01Reference_exact] at hc
    rw [hc]
    refine congrArg (fun a : ℝ => _ + a) ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have ha := sevenCentralNormRowQ_cast sevenMode01RatInput sevenMode01Breal sevenMode01ReferenceQ i.val j
    rw [sevenMode01RatInput_real, sevenMode01Reference_exact] at ha
    rw [ha]
  have hx' := transfer (k := m.k) (xs := xs) (ops := sevenCubeOps)
    (ends := sevenCubeEnds) (M := d.matrix) (D := d.denominator) (R := d.radius)
    (c := (sevenCentralNormCenterQ sevenMode01RatInput sevenMode01ReferenceQ))
    (a := (sevenCentralNormRowQ sevenMode01RatInput sevenMode01ReferenceQ))
    (B := sevenMode01Bint) (den := sevenMode01Scale) (r := sevenMode01rQ)
    calibrated table_correct sevenCubeGraphTopological
    (by decide +kernel) (by decide +kernel) hp hv x hx
  exact hx'.1

#print axioms table_correct
#print axioms calibrated
#print axioms actual_rows_of_accepts
end
end JetWords.CaseV01
end
