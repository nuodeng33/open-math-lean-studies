import ActualBasis481
import ActualDeck481

/-! The local images on the two sheets agree in the original twisted group. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open Set CategoryTheory
noncomputable section

theorem swapped_local_image_le (z : SheetSpace) (hz : z ∉ upperDrop) :
    localTwisted (otherSheet z) ≤ localTwisted z := by
  have hz' : otherSheet z ∉ upperDrop := hz
  have h₁ : MapsTo (𝟙 (TopCat.of SheetSpace)) upperDrop {z}ᶜ :=
    fun y hy he => hz ((show y = z from he) ▸ hy)
  have h₂ : MapsTo (𝟙 (TopCat.of SheetSpace)) upperDrop {otherSheet z}ᶜ :=
    fun y hy he => hz' ((show y = otherSheet z from he) ▸ hy)
  have hs : MapsTo flipSheets {z}ᶜ {otherSheet z}ᶜ :=
    fun _ h he => h ((show Function.Involutive otherSheet from otherSheet_other).injective he)
  have hu : MapsTo flipSheets upperDrop upperDrop := fun _ h => h
  have eq := TopPair.ofSubsetMap_comp_ofSubsetMap_eq h₁ hs hu h₂
    ((Category.id_comp flipSheets).trans (Category.comp_id _).symm)
  have m := congrArg (fun f => TopPair.singularHomologyMap f coeff 25) eq
  rw [TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp] at m
  have m' := congrArg Quiver.Hom.unop m
  rw [unop_comp, unop_comp] at m'
  rw [localTwisted, localTwisted, localImage, localImage, dite_eq_left hz', dite_eq_left hz]
  rintro a ⟨u, rfl⟩
  let v := (TopPair.singularHomologyMap (TopPair.ofSubsetMap flipSheets hs) coeff 25).unop u
  have he : extendAt upperDrop 25 z hz v =
      deckAction (extendAt upperDrop 25 (otherSheet z) hz' u) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom m') u
  refine ⟨-v, ?_⟩
  change toTwisted (extendAt upperDrop 25 z hz (-v)) =
    toTwisted (extendAt upperDrop 25 (otherSheet z) hz' u)
  rw [map_neg, he, map_neg, deck_on_group, neg_neg]

theorem localTwisted_same_base {z w : SheetSpace}
    (h : basePlane w = basePlane z) (hz : z ∉ upperDrop) :
    localTwisted w ≤ localTwisted z := by
  rcases sheet_fiber (z := z) (w := w) h with rfl|rfl
  · exact le_rfl
  · exact swapped_local_image_le z hz

#print axioms swapped_local_image_le
#print axioms localTwisted_same_base
end
end MultiplicationBudget.DropUnion.Twisted481
