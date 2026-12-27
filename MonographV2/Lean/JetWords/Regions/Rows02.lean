import JetWords.Seven
import JetWords.CaseV02.FromSlim
import JetWords.Regions.Window02

-- JetWords.CaseV02.RowsSupport.lean
section
namespace JetWords.CaseV02
open ChapterSixVolume JetWords.Seven
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

theorem table_correct : table sevenMode02Bint sevenMode02Scale sevenMode02rQ d := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · decide +kernel
  · decide +kernel

theorem calibrated (i : Fin 75) :
    entryOf (sevenCentralNormCenterQ sevenMode02RatInput sevenMode02ReferenceQ)
      (sevenCentralNormRowQ sevenMode02RatInput sevenMode02ReferenceQ) xs i := by
  fin_cases i <;> decide +kernel

theorem actual_rows_of_accepts (hp : accepts m xs sevenCubeOps sevenCubeEnds d = true) :
    SevenCentralRowsExact 1 sevenMode02Data := by
  intro v hv
  let x := sevenCentralRawInput sevenMode02Data (sevenWindowR (rects 1)) (sevenConeNormalizedPoint sevenMode02Data v)
  have hx (i : Fin 75) : x i.val =
      ((sevenCentralNormCenterQ sevenMode02RatInput sevenMode02ReferenceQ) i.val : ℝ) +
      ∑ j : Fin 74, ((sevenCentralNormRowQ sevenMode02RatInput sevenMode02ReferenceQ) i.val j : ℝ) * v j := by
    dsimp only [x]
    rw [sevenCentralNormalizedInput_eq]
    have hc := sevenCentralNormCenterQ_cast sevenMode02RatInput sevenMode02Breal sevenMode02ReferenceQ i.val
    rw [sevenMode02RatInput_real, sevenMode02Reference_exact] at hc
    rw [hc]
    refine congrArg (fun a : ℝ => _ + a) ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have ha := sevenCentralNormRowQ_cast sevenMode02RatInput sevenMode02Breal sevenMode02ReferenceQ i.val j
    rw [sevenMode02RatInput_real, sevenMode02Reference_exact] at ha
    rw [ha]
  have hx' := transfer (k := m.k) (xs := xs) (ops := sevenCubeOps)
    (ends := sevenCubeEnds) (M := d.matrix) (D := d.denominator) (R := d.radius)
    (c := (sevenCentralNormCenterQ sevenMode02RatInput sevenMode02ReferenceQ))
    (a := (sevenCentralNormRowQ sevenMode02RatInput sevenMode02ReferenceQ))
    (B := sevenMode02Bint) (den := sevenMode02Scale) (r := sevenMode02rQ)
    calibrated table_correct sevenCubeGraphTopological
    (by decide +kernel) (by decide +kernel) hp hv x hx
  exact hx'.1

#print axioms table_correct
#print axioms calibrated
#print axioms actual_rows_of_accepts
end
end JetWords.CaseV02
end
