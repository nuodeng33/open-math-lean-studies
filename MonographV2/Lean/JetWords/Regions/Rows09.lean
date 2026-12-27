import JetWords.Seven
import JetWords.CaseV09.FromSlim
import JetWords.Regions.Window09

-- JetWords.CaseV09.RowsSupport.lean
section
namespace JetWords.CaseV09
open ChapterSixVolume JetWords.Seven
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

theorem table_correct : table sevenMode09Bint sevenMode09Scale sevenMode09rQ d := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · decide +kernel
  · decide +kernel

theorem calibrated (i : Fin 75) :
    entryOf (sevenCentralNormCenterQ sevenMode09RatInput sevenMode09ReferenceQ)
      (sevenCentralNormRowQ sevenMode09RatInput sevenMode09ReferenceQ) xs i := by
  fin_cases i <;> decide +kernel

theorem actual_rows_of_accepts (hp : accepts m xs sevenCubeOps sevenCubeEnds d = true) :
    SevenCentralRowsExact 8 sevenMode09Data := by
  intro v hv
  let x := sevenCentralRawInput sevenMode09Data (sevenWindowR (rects 8)) (sevenConeNormalizedPoint sevenMode09Data v)
  have hx (i : Fin 75) : x i.val =
      ((sevenCentralNormCenterQ sevenMode09RatInput sevenMode09ReferenceQ) i.val : ℝ) +
      ∑ j : Fin 74, ((sevenCentralNormRowQ sevenMode09RatInput sevenMode09ReferenceQ) i.val j : ℝ) * v j := by
    dsimp only [x]
    rw [sevenCentralNormalizedInput_eq]
    have hc := sevenCentralNormCenterQ_cast sevenMode09RatInput sevenMode09Breal sevenMode09ReferenceQ i.val
    rw [sevenMode09RatInput_real, sevenMode09Reference_exact] at hc
    rw [hc]
    refine congrArg (fun a : ℝ => _ + a) ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have ha := sevenCentralNormRowQ_cast sevenMode09RatInput sevenMode09Breal sevenMode09ReferenceQ i.val j
    rw [sevenMode09RatInput_real, sevenMode09Reference_exact] at ha
    rw [ha]
  have hx' := transfer (k := m.k) (xs := xs) (ops := sevenCubeOps)
    (ends := sevenCubeEnds) (M := d.matrix) (D := d.denominator) (R := d.radius)
    (c := (sevenCentralNormCenterQ sevenMode09RatInput sevenMode09ReferenceQ))
    (a := (sevenCentralNormRowQ sevenMode09RatInput sevenMode09ReferenceQ))
    (B := sevenMode09Bint) (den := sevenMode09Scale) (r := sevenMode09rQ)
    calibrated table_correct sevenCubeGraphTopological
    (by decide +kernel) (by decide +kernel) hp hv x hx
  exact hx'.1

#print axioms table_correct
#print axioms calibrated
#print axioms actual_rows_of_accepts
end
end JetWords.CaseV09
end
