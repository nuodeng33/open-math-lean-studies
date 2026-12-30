import ReusePure
import Mathlib.Data.Fintype.EquivFin

open Module
open scoped Classical
noncomputable section
namespace Reuse

variable {K J V : Type*} [Field K] [AddCommGroup V] [Module K V]


variable [Fintype J]
abbrev Slots (J : Type*) [Fintype J] := Fin (Fintype.card J - 1)

theorem slots (i : J) :
    ∃ h : Slots J → J, (∀ a, i ≠ h a) ∧ ∀ j, i ≠ j → ∃ a, h a = j := by
  let s := Finset.univ.erase i
  have e : Fintype.card (Slots J) = Fintype.card (↥s) := by
    simp [s, Slots]
  let r := Fintype.equivOfCardEq e
  refine ⟨fun a => (r a).val, fun a => ?_,fun j hj => ?_⟩
  · exact (Finset.mem_erase.mp (r a).property).1.symm
  · have h : j ∈ s := Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ _⟩
    obtain ⟨a,ha⟩ := r.surjective ⟨j,h⟩
    exact ⟨a, congrArg Subtype.val ha⟩

end Reuse
end
