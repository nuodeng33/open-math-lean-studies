import JetWords.Seven
import JetWords.CaseV08.FromSlim
import JetWords.Regions.Window08

-- JetWords.CaseV08.RowsSupport.lean
section
namespace JetWords.CaseV08
open ChapterSixVolume JetWords.Seven
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

theorem table_correct : table sevenMode08Bint sevenMode08Scale sevenMode08rQ d := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · decide +kernel
  · decide +kernel

theorem calibrated (i : Fin 75) :
    entryOf (sevenCentralNormCenterQ sevenMode08RatInput sevenMode08ReferenceQ)
      (sevenCentralNormRowQ sevenMode08RatInput sevenMode08ReferenceQ) xs i := by
  fin_cases i <;> decide +kernel

theorem actual_rows_of_accepts (hp : accepts m xs sevenCubeOps sevenCubeEnds d = true) :
    SevenCentralRowsExact 7 sevenMode08Data := by
  intro v hv
  let x := sevenCentralRawInput sevenMode08Data (sevenWindowR (rects 7)) (sevenConeNormalizedPoint sevenMode08Data v)
  have hx (i : Fin 75) : x i.val =
      ((sevenCentralNormCenterQ sevenMode08RatInput sevenMode08ReferenceQ) i.val : ℝ) +
      ∑ j : Fin 74, ((sevenCentralNormRowQ sevenMode08RatInput sevenMode08ReferenceQ) i.val j : ℝ) * v j := by
    dsimp only [x]
    rw [sevenCentralNormalizedInput_eq]
    have hc := sevenCentralNormCenterQ_cast sevenMode08RatInput sevenMode08Breal sevenMode08ReferenceQ i.val
    rw [sevenMode08RatInput_real, sevenMode08Reference_exact] at hc
    rw [hc]
    refine congrArg (fun a : ℝ => _ + a) ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have ha := sevenCentralNormRowQ_cast sevenMode08RatInput sevenMode08Breal sevenMode08ReferenceQ i.val j
    rw [sevenMode08RatInput_real, sevenMode08Reference_exact] at ha
    rw [ha]
  have hx' := transfer (k := m.k) (xs := xs) (ops := sevenCubeOps)
    (ends := sevenCubeEnds) (M := d.matrix) (D := d.denominator) (R := d.radius)
    (c := (sevenCentralNormCenterQ sevenMode08RatInput sevenMode08ReferenceQ))
    (a := (sevenCentralNormRowQ sevenMode08RatInput sevenMode08ReferenceQ))
    (B := sevenMode08Bint) (den := sevenMode08Scale) (r := sevenMode08rQ)
    calibrated table_correct sevenCubeGraphTopological
    (by decide +kernel) (by decide +kernel) hp hv x hx
  exact hx'.1

#print axioms table_correct
#print axioms calibrated
#print axioms actual_rows_of_accepts
end
end JetWords.CaseV08
end
