import ActualComparison481
import SupportMove481
import TwistedGeneration481

/-! Reduction of the bound for the original integral group to the images of
the selected top point classes in the orientation cover. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open Set CategoryTheory
noncomputable section

abbrev projectTwisted : relInt (X := SheetSpace) upperDrop 25 ⟶ twisted25 :=
  ModuleCat.ofHom toTwisted

def localTwisted (z : SheetSpace) : Submodule ℤ twisted25 :=
  localImage projectTwisted z

def cyclicMap (g : twisted25) : ModuleCat.of ℤ ℤ ⟶ twisted25 :=
  ModuleCat.ofHom {
    toFun := fun n : ℤ => n • g
    map_add' := fun i j => add_zsmul g i j
    map_smul' := fun i j => by
      change (i * j : ℤ) • g = twisted25.isModule.smul i (j • g)
      rw [int_smul_eq_zsmul, mul_zsmul] }

theorem bound_from_selected {Y T : ℕ → Set Plane}
    (h : Filtration481 (X := Plane) lowerDrop 25 Y T)
    (g : twisted25) (hg : g + g = 0)
    (hgen : ∀ z : SheetSpace, basePlane z ∈ T 25 →
      localTwisted z ≤ LinearMap.range (cyclicMap g).hom) :
    originalBound := by
  have hv := all_in_range (upper_filtration h) projectTwisted (cyclicMap g)
    (fun z hz hn u => hgen z hz (by
      rw [localTwisted, localImage, dite_eq_left hn]
      exact ⟨u, rfl⟩))
  apply signed_generator_quotient (fun _ : Unit => g) _ g hg (fun _ => .inr (.inl rfl))
  apply top_unique
  intro x _
  obtain ⟨y, rfl⟩ := quotient_map_surjective_of_filtration h x
  obtain ⟨m, hm⟩ := hv y
  rw [← show (m : ℤ) • g = toTwisted y from hm]
  have hmem : g ∈ AddSubgroup.closure (range fun _ : Unit => g) :=
    AddSubgroup.subset_closure (show g ∈ range (fun _ : Unit => g) from ⟨(), rfl⟩)
  exact AddSubgroup.zsmul_mem _ hmem _

#print axioms projectTwisted
#print axioms localTwisted
#print axioms cyclicMap
#print axioms bound_from_selected
end
end MultiplicationBudget.DropUnion.Twisted481
