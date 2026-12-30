import KSFullLineageAll
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

namespace KSSite
open CategoryTheory Opposite KSProjection KSInvariant KSDown
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSRegular (Model)
open TopologicalSpace (Opens)
open KSTranslate (Transport intertwines)
open KSLevel (Weight)
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {S : Model M} {T : Model N} {U : Model P}
    {A : Weight M} {B : Weight N} {C : Weight P}
    {k : Fin 6} {Ω Ψ : Domain} {O : Open}
    {X : V → M →+ M} {Y : V → N →+ N} {F : Transport M} {G : Transport N}
    {p : V} {i j d : ℤ}

abbrev space := TopCat.of KSPatch.D

def functionsOn : space.Presheaf RingCat.{0} where
  obj O := RingCat.of (functions (unop O))
  map e := RingCat.ofHom (cut e.unop.le)
  map_id _ := rfl
  map_comp _ _ := rfl

theorem isSheaf : TopCat.Presheaf.IsSheaf functionsOn := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing functionsOn).mpr
  intro I O f h
  have c : KSInvariant.agrees O f := by
    intro a b z u v
    have q : cut (inf_le_left : O a ⊓ O b ≤ O a) (f a)=
        cut (inf_le_right : O a ⊓ O b ≤ O b) (f b) := h a b
    exact congrFun (congrArg Subtype.val q) ⟨z,u,v⟩
  exact KSInvariant.sheaf O (le_iSup O) f (fun _ t => Opens.mem_iSup.mp t) c

def analytic : TopCat.Sheaf RingCat.{0} space := ⟨functionsOn,isSheaf⟩

abbrev Sheaves := SheafOfModules.{0} analytic

scoped instance canonical : HasDerivedCategory.{1} Sheaves :=
  HasDerivedCategory.standard Sheaves

end
end KSSite