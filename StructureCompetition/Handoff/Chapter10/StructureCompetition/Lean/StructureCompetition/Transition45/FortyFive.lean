module

public import StructureCompetition.Transition45.Split

/-! The four slots are exactly degrees 3, 7, 11 and 15 in the quartic basis. All remaining coordinates stay fixed along a slice. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

def coordinates : Ordinary ≃L[ℝ] Along × Shape :=
  (ordinary_split.trans ((ContinuousLinearEquiv.refl ℝ Extra).prodCongr active_split)).trans
    (ContinuousLinearEquiv.prodAssoc ℝ Extra Others Shape).symm

theorem coordinates_cubic (v : Ordinary) (i : Fin 4) :
    (coordinates v).2 i = v (slot (cubicSlot i)) := rfl

theorem coordinates_other (v : Ordinary) (i : Fin 35) :
    (coordinates v).1.2 i = v (slot (otherSlot i)) := rfl

theorem coordinates_free (v : Ordinary) (i : Fin 6) :
    (coordinates v).1.1 i = v (freeSlot i) := rfl

theorem four_directions (v z : Ordinary) :
    (coordinates v).1 = (coordinates z).1 ↔
    ∀ j : Fin 45, (∀ i : Fin 4, j.val ≠ 4*i.val+3) → v j = z j := by
  have free (i : Fin 6) : ∀ k : Fin 4, (freeSlot i).val ≠ 4*k.val+3 := by
    intro k
    simp only [freeSlot]
    split_ifs <;> omega
  have other (i : Fin 35) : ∀ k : Fin 4, (slot (otherSlot i)).val ≠ 4*k.val+3 := by
    intro k he
    rw [←cubic_slot k] at he
    have eq := Fin.ext he
    have same : (Sum.inr (otherSlot i) : Fin 6 ⊕ Fin 39) = Sum.inr (cubicSlot k) :=
      ambient_slots.1 eq
    have bad : (Sum.inl i : Fin 35 ⊕ Fin 4) = Sum.inr k := active_slots.1 (Sum.inr.inj same)
    cases bad
  constructor
  · intro h j avoid
    obtain ⟨i,rfl⟩ := ambient_slots.2 j
    rcases i with i|i
    · exact congrArg (fun a : Along => a.1 i) h
    obtain ⟨l,rfl⟩ := active_slots.2 i
    rcases l with l|l
    · exact congrArg (fun a : Along => a.2 l) h
    exact (avoid l (cubic_slot l)).elim
  intro h
  exact Prod.ext (funext fun i => h _ (free i)) (funext fun i => h _ (other i))

theorem forty_five : Module.finrank ℝ (Along × Shape) = 45 ∧
    Module.finrank ℝ (Track × ℝ) = 39 := by
  simp [Along,Extra,Others,Shape,Track,Module.finrank_prod]

end
end StructureCompetition.Transition45
