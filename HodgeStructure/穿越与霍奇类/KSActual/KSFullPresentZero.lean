import KSFullUntieBoth

namespace KSPresent
open CategoryTheory CategoryTheory.Limits Filter Topology KSProjection
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap surface)
open KSSite (Sheaves)
open KSBundle (Bundle geometric)
open KSValuation (atLift)
open KSConvey (Ambient vertex)
open KSProbe (seen inspect)
open scoped KSProbe KSSite
variable {W : Type} [AddCommGroup W] [Module ℂ W] {G : KSTranslate.Transport W}
    {H : Set V} {k : Fin 6} {p : V}

def staysOut (H : Set V) := ∀ p ∉ H, ∀ᶠ z in 𝓝 p, z ∉ H

theorem emptySection (b : Bundle G) (O : KSSections.Open) (h : ∀ z ∈ O, z ∉ H)
    (x : KSBundle.sections k H b (image k O)) : x=0 := by
  apply Subtype.ext
  funext z
  obtain ⟨r,l,a⟩ := (membership.mp z.property : planeMap k z.val ∈ image k O)
  let w : above k (image k O) := ⟨r,enclosed k O l⟩
  obtain ⟨j,e,_⟩ := (free w z).mp (Subtype.ext a)
  subst z
  change x.val (deck j w)=0
  rw [x.property.deckLaw,x.property.vanishes w (h r l),map_zero]

theorem emptyStalk (b : Bundle G) (h : ∀ᶠ z in 𝓝 p, z ∉ H) :
    IsZero ((atLift k p).obj (geometric k H b)) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  have t (x : KSValuation.fibre k p (geometric k H b)) : x=0 := by
    obtain ⟨Ω,l,y,rfl⟩ := KSValuation.imageRep k p (geometric k H b) x
    have w : ∀ᶠ z in 𝓝 p, z ∈ above k Ω :=
      (above k Ω).isOpen.mem_nhds (membership.mpr l)
    obtain ⟨O,e,r⟩ := KSFibre.shrink (h.and w)
    have d : image k O ≤ Ω := KSNative.project O (fun z f => (r z f).2)
    have v : planeMap k p ∈ image k O := ⟨p,e,rfl⟩
    have a : KSBundle.drop k H b d y = 0 := emptySection b O (fun z f => (r z f).1) _
    have c : KSValuation.image k p (geometric k H b) v (KSBundle.drop k H b d y) =
        KSValuation.image k p (geometric k H b) l y :=
      TopCat.Presheaf.germ_res_apply (geometric k H b).val.presheaf (homOfLE d) _ v y
    rw [←c,a]
    exact map_zero (TopCat.Presheaf.germ (geometric k H b).val.presheaf
      (image k O) (planeMap k p) v).hom
  exact ⟨fun x y => (t x).trans (t y).symm⟩

end
end KSPresent