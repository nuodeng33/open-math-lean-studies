import JetWords.Seven
import JetWords.CaseV06.FromSlim
import JetWords.Regions.Window06

-- JetWords.CaseV06.RowsSupport.lean
section
namespace JetWords.CaseV06
open ChapterSixVolume JetWords.Seven
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

theorem table_correct : table sevenMode06Bint sevenMode06Scale sevenMode06rQ d := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · decide +kernel
  · decide +kernel

theorem calibrated (i : Fin 75) :
    entryOf (sevenCentralNormCenterQ sevenMode06RatInput sevenMode06ReferenceQ)
      (sevenCentralNormRowQ sevenMode06RatInput sevenMode06ReferenceQ) xs i := by
  fin_cases i <;> decide +kernel

theorem actual_rows_of_accepts (hp : accepts m xs sevenCubeOps sevenCubeEnds d = true) :
    SevenCentralRowsExact 5 sevenMode06Data := by
  intro v hv
  let x := sevenCentralRawInput sevenMode06Data (sevenWindowR (rects 5)) (sevenConeNormalizedPoint sevenMode06Data v)
  have hx (i : Fin 75) : x i.val =
      ((sevenCentralNormCenterQ sevenMode06RatInput sevenMode06ReferenceQ) i.val : ℝ) +
      ∑ j : Fin 74, ((sevenCentralNormRowQ sevenMode06RatInput sevenMode06ReferenceQ) i.val j : ℝ) * v j := by
    dsimp only [x]
    rw [sevenCentralNormalizedInput_eq]
    have hc := sevenCentralNormCenterQ_cast sevenMode06RatInput sevenMode06Breal sevenMode06ReferenceQ i.val
    rw [sevenMode06RatInput_real, sevenMode06Reference_exact] at hc
    rw [hc]
    refine congrArg (fun a : ℝ => _ + a) ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have ha := sevenCentralNormRowQ_cast sevenMode06RatInput sevenMode06Breal sevenMode06ReferenceQ i.val j
    rw [sevenMode06RatInput_real, sevenMode06Reference_exact] at ha
    rw [ha]
  have hx' := transfer (k := m.k) (xs := xs) (ops := sevenCubeOps)
    (ends := sevenCubeEnds) (M := d.matrix) (D := d.denominator) (R := d.radius)
    (c := (sevenCentralNormCenterQ sevenMode06RatInput sevenMode06ReferenceQ))
    (a := (sevenCentralNormRowQ sevenMode06RatInput sevenMode06ReferenceQ))
    (B := sevenMode06Bint) (den := sevenMode06Scale) (r := sevenMode06rQ)
    calibrated table_correct sevenCubeGraphTopological
    (by decide +kernel) (by decide +kernel) hp hv x hx
  exact hx'.1

#print axioms table_correct
#print axioms calibrated
#print axioms actual_rows_of_accepts
end
end JetWords.CaseV06
end
