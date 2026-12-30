import KSFullSiteBase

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

variable (k : Fin 6) (a : Stage S A X F) (i : ℤ)

def groupOn : space.Presheaf AddCommGrpCat.{0} where
  obj O := AddCommGrpCat.of (fixed k (unop O) a i)
  map e := AddCommGrpCat.ofHom (shrinks k e.unop.le a i).toAddMonoidHom
  map_id _ := rfl
  map_comp _ _ := rfl

theorem groupSheaf : TopCat.Presheaf.IsSheaf (groupOn k a i) := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro I O f h
  have c : KSDown.agrees (k:=k) (u:=a) (i:=i) O f := by
    intro r l z p q
    have w : KSDown.restrict (inf_le_left : O r ⊓ O l ≤ O r) (f r)=
        KSDown.restrict (inf_le_right : O r ⊓ O l ≤ O l) (f l) := h r l
    have d : z ∈ above k (O r ⊓ O l) := ⟨p,q⟩
    exact congrArg (fun x : fixed k (O r ⊓ O l) a i => x.val.val ⟨z,d⟩) w
  exact KSDown.sheaf O (le_iSup O) f (fun _ t => Opens.mem_iSup.mp t) c

def sections : PresheafOfModules.{0} functionsOn := by
  letI : ∀ O, Module (functionsOn.obj O) ((groupOn k a i).obj O) :=
    fun O => inferInstanceAs (Module (functions (unop O)) (fixed k (unop O) a i))
  exact PresheafOfModules.ofPresheaf (groupOn k a i) (fun {_ _} e r m =>
    KSDown.linear e.unop.le r m)

def term : Sheaves := ⟨sections k a i,groupSheaf k a i⟩

end
end KSSite