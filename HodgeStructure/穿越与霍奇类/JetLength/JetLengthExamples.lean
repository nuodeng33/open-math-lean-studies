import JetLengthSubsets

namespace JetLength

open Finset
variable (K I : Type) [Field K] [Fintype I] [DecidableEq I]

theorem individual :
    IsLeast {m | attain (axisLabels K (slots I 1)) m} (Fintype.card I + 1) := by
  have h := at_most I K 1
  simpa [sum_range_succ,add_comm] using h

theorem six :
    IsLeast {m | attain (axisLabels K (slots (Fin 6) 1)) m} 7 ∧
    IsLeast {m | attain (axisLabels K (slots (Fin 6) 2)) m} 22 ∧
    IsLeast {m | attain (axisLabels K (fun _ : Unit => (univ : Finset (Fin 6)))) m} 64 := by
  have h := at_most (Fin 6) K 2
  have h2 : ∑ j ∈ range (2+1), (Fintype.card (Fin 6)).choose j = 22 := by
    rw [Fintype.card_fin]
    decide
  rw [h2] at h
  exact ⟨by simpa using individual K (Fin 6), h, by simpa using simultaneous K (Fin 6)⟩

end JetLength
