import KSFullOctetGlue

namespace KSOctet
open Filter Topology KSPatch KSOuter
open scoped Matrix Manifold ContDiff
noncomputable section

open CategoryTheory Opposite

abbrev space := TopCat.of Points

def functionsOn : space.Presheaf RingCat.{0} where
  obj O := RingCat.of (functions (unop O))
  map e := RingCat.ofHom (cut e.unop.le)
  map_id _ := rfl
  map_comp _ _ := rfl

theorem isSheaf : TopCat.Presheaf.IsSheaf functionsOn := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing functionsOn).mpr
  intro I O f h
  have c : agrees O f := by
    intro a b z u v
    have q : cut (inf_le_left : O a ⊓ O b ≤ O a) (f a)=
        cut (inf_le_right : O a ⊓ O b ≤ O b) (f b) := h a b
    exact congrFun (congrArg Subtype.val q) ⟨z,u,v⟩
  exact glue O (le_iSup O) f (fun _ t => TopologicalSpace.Opens.mem_iSup.mp t) c

def analytic : TopCat.Sheaf RingCat.{0} space := ⟨functionsOn,isSheaf⟩

abbrev Sheaves := SheafOfModules.{0} analytic

scoped instance canonical : HasDerivedCategory.{1} Sheaves :=
  HasDerivedCategory.standard Sheaves

end
end KSOctet