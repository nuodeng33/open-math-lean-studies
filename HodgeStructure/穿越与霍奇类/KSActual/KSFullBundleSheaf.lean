import KSFullBundleGlue

namespace KSBundle
open Filter Topology KSProjection KSRegular KSNative KSInvariant
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSRegular (Model)
open TopologicalSpace (Opens)
open KSTranslate (Transport)
open KSLevel (Weight)
open KSPlane (Δ shift)
open KSPin (defined)
open KSRestrict (reads smaller)
open scoped KSRestrict
open KSDown (Stage)
variable {M W : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]
    {S : Model M} {A : Weight M} {X : V → M →+ M} {F : Transport M}
    {k : Fin 6} {Ω Ψ Θ : Domain} {u : Stage S A X F} {q : V → M →ₗ[ℂ] W}
    {i : ℤ}
variable {H : Set V} {G : Transport W}
open KSSite (space functionsOn Sheaves)
open CategoryTheory Opposite

variable (k : Fin 6) (H : Set V) (b : Bundle G)

def groupOn : space.Presheaf AddCommGrpCat.{0} where
  obj O := AddCommGrpCat.of (sections k H b (unop O))
  map e := AddCommGrpCat.ofHom (drop k H b e.unop.le).toAddMonoidHom
  map_id _ := rfl
  map_comp _ _ := rfl

theorem isSheaf : TopCat.Presheaf.IsSheaf (groupOn k H b) := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro I O f h
  have c : agrees (k:=k) (H:=H) (b:=b) O f := by
    intro r l z p t
    have w : drop k H b (inf_le_left : O r ⊓ O l ≤ O r) (f r)=
        drop k H b (inf_le_right : O r ⊓ O l ≤ O l) (f l) := h r l
    have d : z ∈ above k (O r ⊓ O l) := ⟨p,t⟩
    exact congrArg (fun x : sections k H b (O r ⊓ O l) => x.val ⟨z,d⟩) w
  exact glue O (le_iSup O) f (fun _ t => Opens.mem_iSup.mp t) c

def presheaf : PresheafOfModules.{0} functionsOn := by
  letI : ∀ O, Module (functionsOn.obj O) ((groupOn k H b).obj O) :=
    fun O => inferInstanceAs (Module (functions (unop O)) (sections k H b (unop O)))
  exact PresheafOfModules.ofPresheaf (groupOn k H b) (fun {_ _} _ _ _ => rfl)

/-- Direct image of the equivariant holomorphic fibre W along the locus H.
The definition only involves the locus, its deck action and the covering projection. -/
def geometric : Sheaves := ⟨presheaf k H b,isSheaf k H b⟩

end
end KSBundle