module

public import StructureCompetition.Transition45.Transition

/-! The four sign indicators realize exactly every count from three to ten. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

def signFor (j : Fin 8) : Signs :=
  fun i => if i = 0 then decide (j.val % 2 = 1) else decide (i.val ≤ j.val/2)

theorem bits_for : ∀ j : Fin 8, bits (signFor j) = j.val+3 := by decide +kernel

theorem bits_range : range bits = Icc 3 10 := by
  ext n
  constructor
  · rintro ⟨σ,rfl⟩
    rw [bits,Fin.sum_univ_three,mem_Icc]
    split_ifs <;> omega
  intro hn
  rw [mem_Icc] at hn
  let j : Fin 8 := ⟨n-3,by omega⟩
  refine ⟨signFor j,(bits_for j).trans ?_⟩
  change n-3+3 = _
  omega

end
end StructureCompetition.Transition45
