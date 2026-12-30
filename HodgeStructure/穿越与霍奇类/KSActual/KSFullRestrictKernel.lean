import KSFullRestrictStalk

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

open KSValuation (atLift)
open Filter Topology KSPin
variable (k : Fin 6) (p : V) (u : Stage S A X F) (q : V → M →ₗ[ℂ] W) (i : ℤ)

theorem cutZero (h : planeMap k p ∈ Ω) (x : fixed k Ω u i)
    (e : observation k p u q i (KSStem.down k h x)=0) :
    ∀ᶠ z in 𝓝 p, q z (KSSections.extend (above k Ω) x.val.val z)=0 := by
  rw [onSection] at e
  let B := onSupport k u q i
  have a : KSValuation.image k p B h (readLinear k u q i Ω x)=
      KSValuation.image k p B h 0 :=
    e.trans (map_zero (TopCat.Presheaf.germ B.val.presheaf Ω (planeMap k p) h).hom).symm
  obtain ⟨L,t,m,n,r⟩ := TopCat.Presheaf.germ_eq B.val.presheaf (planeMap k p) h h _ _ a
  filter_upwards [(above k L).isOpen.mem_nhds (membership.mpr t)] with z b
  rw [KSSections.inside _ _ (upper k m.le b)]
  exact congrArg (fun y : values k u q i L => y.val ⟨z,b⟩) r

theorem kernel {f : V → M} (t : defined p S A i f)
    (e : observation k p u q i (mk t)=0) : ∀ᶠ z in 𝓝 p, q z (f z)=0 := by
  obtain ⟨Ω,h,x,a⟩ := KSStem.onBase k u (mk t)
  rw [←a] at e
  have b := (KSPin.eq (h:=KSStem.allowed (membership.mpr h) x.val) (t:=t)).mp a
  filter_upwards [b,cutZero k p u q i h x e] with z c d
  exact (congrArg (q z) c.symm).trans d

end
end KSRestrict