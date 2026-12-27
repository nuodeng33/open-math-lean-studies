import JetWords.Seven
import JetWords.CaseV10.FromSlim
import JetWords.Regions.Window10

-- JetWords.CaseV10.RowsSupport.lean
section
namespace JetWords.CaseV10
open ChapterSixVolume JetWords.Seven
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

theorem table_correct : table sevenMode10Bint sevenMode10Scale sevenMode10rQ d := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · decide +kernel
  · decide +kernel

theorem calibrated (i : Fin 75) :
    entryOf (sevenCentralNormCenterQ sevenMode10RatInput sevenMode10ReferenceQ)
      (sevenCentralNormRowQ sevenMode10RatInput sevenMode10ReferenceQ) xs i := by
  fin_cases i <;> decide +kernel

theorem actual_rows_of_accepts (hp : accepts m xs sevenCubeOps sevenCubeEnds d = true) :
    SevenCentralRowsExact 9 sevenMode10Data := by
  intro v hv
  let x := sevenCentralRawInput sevenMode10Data (sevenWindowR (rects 9)) (sevenConeNormalizedPoint sevenMode10Data v)
  have hx (i : Fin 75) : x i.val =
      ((sevenCentralNormCenterQ sevenMode10RatInput sevenMode10ReferenceQ) i.val : ℝ) +
      ∑ j : Fin 74, ((sevenCentralNormRowQ sevenMode10RatInput sevenMode10ReferenceQ) i.val j : ℝ) * v j := by
    dsimp only [x]
    rw [sevenCentralNormalizedInput_eq]
    have hc := sevenCentralNormCenterQ_cast sevenMode10RatInput sevenMode10Breal sevenMode10ReferenceQ i.val
    rw [sevenMode10RatInput_real, sevenMode10Reference_exact] at hc
    rw [hc]
    refine congrArg (fun a : ℝ => _ + a) ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have ha := sevenCentralNormRowQ_cast sevenMode10RatInput sevenMode10Breal sevenMode10ReferenceQ i.val j
    rw [sevenMode10RatInput_real, sevenMode10Reference_exact] at ha
    rw [ha]
  have hx' := transfer (k := m.k) (xs := xs) (ops := sevenCubeOps)
    (ends := sevenCubeEnds) (M := d.matrix) (D := d.denominator) (R := d.radius)
    (c := (sevenCentralNormCenterQ sevenMode10RatInput sevenMode10ReferenceQ))
    (a := (sevenCentralNormRowQ sevenMode10RatInput sevenMode10ReferenceQ))
    (B := sevenMode10Bint) (den := sevenMode10Scale) (r := sevenMode10rQ)
    calibrated table_correct sevenCubeGraphTopological
    (by decide +kernel) (by decide +kernel) hp hv x hx
  exact hx'.1

#print axioms table_correct
#print axioms calibrated
#print axioms actual_rows_of_accepts
end
end JetWords.CaseV10
end
