import KSFullRestrictGluing

namespace KSRestrict
open CategoryTheory Opposite KSProjection KSInvariant KSDown
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSRegular (Model)
open TopologicalSpace (Opens)
open KSTranslate (Transport)
open KSLevel (Weight)
open KSSite (space functionsOn Sheaves)
variable {M W : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]
    {S : Model M} {A : Weight M} {X : V → M →+ M} {F : Transport M}
    {k : Fin 6} {Ω Ψ Θ : Domain} {u : Stage S A X F} {q : V → M →ₗ[ℂ] W}
    {i : ℤ}

variable (k : Fin 6) (u : Stage S A X F) (q : V → M →ₗ[ℂ] W) (i : ℤ)

def groupOn : space.Presheaf AddCommGrpCat.{0} where
  obj O := AddCommGrpCat.of (values k u q i (unop O))
  map e := AddCommGrpCat.ofHom (drop k u q i e.unop.le).toAddMonoidHom
  map_id _ := rfl
  map_comp _ _ := rfl

theorem isSheaf : TopCat.Presheaf.IsSheaf (groupOn k u q i) := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro I O f h
  have c : agrees (k:=k) (u:=u) (q:=q) (i:=i) O f := by
    intro r l z p t
    have w : drop k u q i (inf_le_left : O r ⊓ O l ≤ O r) (f r)=
        drop k u q i (inf_le_right : O r ⊓ O l ≤ O l) (f l) := h r l
    have d : z ∈ above k (O r ⊓ O l) := ⟨p,t⟩
    exact congrArg (fun x : values k u q i (O r ⊓ O l) => x.val ⟨z,d⟩) w
  exact glue O (le_iSup O) f (fun _ t => Opens.mem_iSup.mp t) c

def sections : PresheafOfModules.{0} functionsOn := by
  letI : ∀ O, Module (functionsOn.obj O) ((groupOn k u q i).obj O) :=
    fun O => inferInstanceAs (Module (functions (unop O)) (values k u q i (unop O)))
  exact PresheafOfModules.ofPresheaf (groupOn k u q i) (fun {_ _} _ _ _ => rfl)

def onSupport : Sheaves := ⟨sections k u q i,isSheaf k u q i⟩

def read : KSSite.term k u i ⟶ onSupport k u q i where
  val :=
    { app := fun O => by
        let w := ModuleCat.ofHom (R:=↥(functions (unop O)))
          (X:=↥(fixed k (unop O) u i)) (Y:=↥(values k u q i (unop O)))
          (readLinear k u q i (unop O))
        exact w
      naturality := by
        intro O L e
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact Subtype.ext (readsSmaller (q:=q) e.unop.le x).symm }

end
end KSRestrict