import JetWords.Seven
import JetWords.CaseV03.FromSlim
import JetWords.Regions.Window03

-- JetWords.CaseV03.RowsSupport.lean
section
namespace JetWords.CaseV03
open ChapterSixVolume JetWords.Seven
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

theorem table_correct : table sevenMode03Bint sevenMode03Scale sevenMode03rQ d := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · decide +kernel
  · decide +kernel

theorem calibrated (i : Fin 75) :
    entryOf (sevenCentralNormCenterQ sevenMode03RatInput sevenMode03ReferenceQ)
      (sevenCentralNormRowQ sevenMode03RatInput sevenMode03ReferenceQ) xs i := by
  fin_cases i <;> decide +kernel

theorem actual_rows_of_accepts (hp : accepts m xs sevenCubeOps sevenCubeEnds d = true) :
    SevenCentralRowsExact 2 sevenMode03Data := by
  intro v hv
  let x := sevenCentralRawInput sevenMode03Data (sevenWindowR (rects 2)) (sevenConeNormalizedPoint sevenMode03Data v)
  have hx (i : Fin 75) : x i.val =
      ((sevenCentralNormCenterQ sevenMode03RatInput sevenMode03ReferenceQ) i.val : ℝ) +
      ∑ j : Fin 74, ((sevenCentralNormRowQ sevenMode03RatInput sevenMode03ReferenceQ) i.val j : ℝ) * v j := by
    dsimp only [x]
    rw [sevenCentralNormalizedInput_eq]
    have hc := sevenCentralNormCenterQ_cast sevenMode03RatInput sevenMode03Breal sevenMode03ReferenceQ i.val
    rw [sevenMode03RatInput_real, sevenMode03Reference_exact] at hc
    rw [hc]
    refine congrArg (fun a : ℝ => _ + a) ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have ha := sevenCentralNormRowQ_cast sevenMode03RatInput sevenMode03Breal sevenMode03ReferenceQ i.val j
    rw [sevenMode03RatInput_real, sevenMode03Reference_exact] at ha
    rw [ha]
  have hx' := transfer (k := m.k) (xs := xs) (ops := sevenCubeOps)
    (ends := sevenCubeEnds) (M := d.matrix) (D := d.denominator) (R := d.radius)
    (c := (sevenCentralNormCenterQ sevenMode03RatInput sevenMode03ReferenceQ))
    (a := (sevenCentralNormRowQ sevenMode03RatInput sevenMode03ReferenceQ))
    (B := sevenMode03Bint) (den := sevenMode03Scale) (r := sevenMode03rQ)
    calibrated table_correct sevenCubeGraphTopological
    (by decide +kernel) (by decide +kernel) hp hv x hx
  exact hx'.1

#print axioms table_correct
#print axioms calibrated
#print axioms actual_rows_of_accepts
end
end JetWords.CaseV03
end
