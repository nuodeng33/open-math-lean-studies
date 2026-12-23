module

public import StructureCompetition.Transition45.Indices

/-! Concrete continuous linear reindexings of all forty-five ordinary coefficients. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {I J K : Type*}

def partition (e : I ⊕ J ≃ K) : (K → ℝ) ≃ₗ[ℝ] (I → ℝ) × (J → ℝ) where
  toFun x := (fun i => x (e (.inl i)),fun j => x (e (.inr j)))
  invFun x := fun k => Sum.elim x.1 x.2 (e.symm k)
  left_inv x := by
    funext k
    obtain ⟨u,rfl⟩ := e.surjective k
    simp only [e.symm_apply_apply]
    cases u <;> rfl
  right_inv x := by
    refine Prod.ext ?_ ?_ <;> funext i <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev Extra := Fin 6 → ℝ
abbrev Others := Fin 35 → ℝ
abbrev Along := Extra × Others
abbrev Track := Fin 38 → ℝ

def ordinary_split : Ordinary ≃L[ℝ] Extra × Slots :=
  (partition (Equiv.ofBijective _ ambient_slots)).toContinuousLinearEquiv

def active_split : Slots ≃L[ℝ] Others × Shape :=
  (partition (Equiv.ofBijective _ active_slots)).toContinuousLinearEquiv

theorem ordinary_active (a : Ordinary) (i : Fin 39) : (ordinary_split a).2 i = a (slot i) := rfl
theorem read_cubic (a : Slots) (i : Fin 4) : (active_split a).2 i = a (cubicSlot i) := rfl
theorem read_other (a : Slots) (i : Fin 35) : (active_split a).1 i = a (otherSlot i) := rfl

end
end StructureCompetition.Transition45
