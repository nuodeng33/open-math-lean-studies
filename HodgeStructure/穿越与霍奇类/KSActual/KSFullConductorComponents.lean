import KSFullValuationExact

namespace KSConductor
open CategoryTheory Opposite KSProjection KSDown KSSite KSValuation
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
    {Ω Ψ : Domain} {O : Open}
    {X : V → M →+ M} {Y : V → N →+ N} {F : Transport M} {G : Transport N}
    {i j d : ℤ}

open KSStem (coefficient down)
open KSPin (piece R)
variable (k : Fin 6) (p : V) (a : Stage S A X F) (b : Stage T B Y G)

def takeGerm (i : ℤ) (h : planeMap k p ∈ Ω) :
    fixed k Ω a i →ₛₗ[coefficient k h] fibre k p (term k a i) where
  toFun := KSValuation.image k p (term k a i) h
  map_add' x y := map_add (TopCat.Presheaf.germ (term k a i).val.presheaf Ω (planeMap k p) h).hom x y
  map_smul' r x := germSmul k p (term k a i) h r x

theorem pointRes (i : ℤ) (e : Ω ≤ Ψ) (h : planeMap k p ∈ Ω) (x : fixed k Ψ a i) :
    takeGerm k p a i h (KSDown.restrict e x)=takeGerm k p a i (e h) x :=
  TopCat.Presheaf.germ_res_apply (term k a i).val.presheaf (homOfLE e) _ h x

theorem comparison (i : ℤ) :
    ∃! f : piece p S A i →ₗ[R p] fibre k p (term k a i),
      ∀ {Ω : Domain} (h : planeMap k p ∈ Ω) (x : fixed k Ω a i),
      f (down k h x)=takeGerm k p a i h x :=
  KSStem.colimit k p a i (fun h => takeGerm k p a i h) (fun e => pointRes k p a i e)

def component (i : ℤ) : piece p S A i →ₗ[R p] fibre k p (term k a i) :=
  Classical.choose (comparison k p a i).exists

theorem atSection (h : planeMap k p ∈ Ω) (x : fixed k Ω a i) :
    component k p a i (down k h x)=takeGerm k p a i h x :=
  Classical.choose_spec (comparison k p a i).exists h x

end
end KSConductor