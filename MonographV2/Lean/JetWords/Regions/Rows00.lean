import JetWords.Seven
import JetWords.CaseV00.Data
import JetWords.Regions.Link09
import JetWords.Regions.Link13

-- JetWords.CaseV00.RowsSupport.lean
section
namespace JetWords.CaseV00
open ChapterSixVolume JetWords.Seven
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

theorem table_correct : table sevenMode0Bint sevenMode0Scale sevenMode0rQ d := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · decide +kernel
  · decide +kernel

theorem calibrated (i : Fin 75) :
    entryOf sevenMode0NormCenterQ
      sevenMode0NormRowQ xs i := by
  fin_cases i <;> decide +kernel

theorem actual_rows_of_accepts (hp : accepts m xs sevenConeOps sevenConeEnds d = true) :
    SevenMode0AllRows := by
  intro v hv
  let x := sevenConeBoxInput sevenMode0Data (sevenConeNormalizedPoint sevenMode0Data v)
  have hx (i : Fin 75) : x i.val =
      (sevenMode0NormCenterQ i.val : ℝ) +
      ∑ j : Fin 74, (sevenMode0NormRowQ i.val j : ℝ) * v j := by
    dsimp only [x]
    rw [sevenConeNormalizedInput_eq, sevenMode0NormCenter_cast]
    simp_rw [sevenMode0NormRow_cast]
  have hx' := transfer (k := m.k) (xs := xs) (ops := sevenConeOps)
    (ends := sevenConeEnds) (M := d.matrix) (D := d.denominator) (R := d.radius)
    (c := sevenMode0NormCenterQ)
    (a := sevenMode0NormRowQ)
    (B := sevenMode0Bint) (den := sevenMode0Scale) (r := sevenMode0rQ)
    calibrated table_correct sevenConeGraphTopological
    (by decide +kernel) (by decide +kernel) hp hv x hx
  exact hx'.1

#print axioms table_correct
#print axioms calibrated
#print axioms actual_rows_of_accepts
end
end JetWords.CaseV00
end
