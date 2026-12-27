import LiftSwap481
import ActualLES481

/-! The actual orientation cover. The two lifts of a cochain contribute
opposite elements in the integral twisted group. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open CategoryTheory HomologicalComplex
noncomputable section

def flipSheets : TopCat.of SheetSpace ⟶ TopCat.of SheetSpace :=
  TopCat.ofHom ⟨otherSheet, otherSheet_continuous⟩

def deckPair : TopPair.ofSubset upperDrop ⟶ TopPair.ofSubset upperDrop :=
  TopPair.ofSubsetMap flipSheets (fun _ h => h)

def deckAction : upper25 →ₗ[ℤ] upper25 :=
  (TopPair.singularHomologyMap deckPair coeff 25).unop.hom

theorem deck_on_cochains :
    Limits.kernel.ι transfer ≫ TopPair.singularChainComplexMap deckPair coeff =
      -Limits.kernel.ι transfer := by
  have hp : IsCoveringMap forgetSheet := basePlane_isCoveringMap
  have hs : Function.Surjective forgetSheet := basePlane_surjective
  exact rel_kernel_swap coeff forgetSheet flipSheets hp hs (fun _ => rfl)
    otherSheet_other (fun _ _ h => sheet_fiber h) lowerDrop (fun _ h => h)

theorem deck_on_group (a : upper25) : toTwisted (deckAction a) = -toTwisted a := by
  have h :
      homologyMap (Limits.kernel.ι transfer) 25 ≫
        homologyMap (TopPair.singularChainComplexMap deckPair coeff) 25 =
      -homologyMap (Limits.kernel.ι transfer) 25 := by
    rw [← homologyMap_comp, deck_on_cochains, homologyMap_neg]
  have h' := congrArg Quiver.Hom.unop h
  rw [unop_comp, unop_neg] at h'
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h') a

#print axioms flipSheets
#print axioms deckPair
#print axioms deckAction
#print axioms deck_on_cochains
#print axioms deck_on_group
end
end MultiplicationBudget.DropUnion.Twisted481
