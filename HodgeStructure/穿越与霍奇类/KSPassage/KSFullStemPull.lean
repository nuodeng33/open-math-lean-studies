import KSFullStemScalar

namespace KSStem
open Filter Topology KSProjection KSInvariant KSDown KSPin
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSRegular (Model germ)
open KSSections (Open degree)
open KSTranslate (Transport intertwines)
open KSLevel (Weight)
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {S : Model M} {T : Model N} {U : Model P}
    {A : Weight M} {B : Weight N} {C : Weight P}
    {k : Fin 6} {Ω Ψ : Domain} {O : Open}
    {X : V → M →+ M} {Y : V → N →+ N} {F : Transport M} {G : Transport N}
    {p : V} {i j d : ℤ}

def coefficient (k : Fin 6) (h : planeMap k p ∈ Ω) : functions Ω →+* R p :=
  (ringAt (membership.mpr h)).comp (includeAt k Ω)

theorem scalarRestrict (k : Fin 6) (e : Ψ ≤ Ω) (h : planeMap k p ∈ Ψ) (a : functions Ω) :
    coefficient k h (cut e a) = coefficient k (e h) a :=
  ringSmaller (upper k e) h (includeAt k Ω a)

theorem scalarExists (k : Fin 6) (x : R p) :
    ∃ Ω : Domain, ∃ h : planeMap k p ∈ Ω, ∃ a : functions Ω, coefficient k h a=x := by
  obtain ⟨O,e,f,rfl⟩ := ringNear x
  obtain ⟨L,r,l,b⟩ := localSheet k e
  let g := KSSections.restrictScalar l f
  let a := (chartEquiv b).symm g
  refine ⟨image k L,⟨p,r,rfl⟩,a,?_⟩
  exact (ringSmaller b.bound r (includeAt k _ a)).symm.trans
    ((congrArg (ringAt r) (extendScalar b g)).trans (ringSmaller l r f))

theorem scalarEqual (k : Fin 6) (t : planeMap k p ∈ Ω) (b : planeMap k p ∈ Ψ)
    (f : functions Ω) (g : functions Ψ) :
    coefficient k t f = coefficient k b g ↔
    ∃ O : Domain, ∃ e : O ≤ Ω, ∃ m : O ≤ Ψ, planeMap k p ∈ O ∧ cut e f=cut m g := by
  constructor
  · intro q
    have d : KSSections.extend (above k Ω) (includeAt k Ω f).val =ᶠ[𝓝 p]
        KSSections.extend (above k Ψ) (includeAt k Ψ g).val := (scalarEq (h:=(includeAt k Ω f).property p (membership.mpr t))
          (t:=(includeAt k Ψ g).property p (membership.mpr b))).mp q
    have sa : ∀ᶠ z in 𝓝 p, z ∈ above k Ω := (above k Ω).isOpen.mem_nhds (membership.mpr t)
    have sb : ∀ᶠ z in 𝓝 p, z ∈ above k Ψ := (above k Ψ).isOpen.mem_nhds (membership.mpr b)
    obtain ⟨L,h,y⟩ := KSFibre.shrink (sa.and (sb.and d))
    obtain ⟨U,r,m,a⟩ := localSheet k h
    have c (x : U) := y x.val (m x.property)
    have n : image k U ≤ Ω := by
      rintro _ ⟨z,u,rfl⟩
      exact (c ⟨z,u⟩).1
    have v : image k U ≤ Ψ := by
      rintro _ ⟨z,u,rfl⟩
      exact (c ⟨z,u⟩).2.1
    refine ⟨image k U,n,v,⟨p,r,rfl⟩,?_⟩
    apply chartInjective a
    apply Subtype.ext
    funext x
    obtain ⟨w,j,d'⟩ := c x
    rw [KSSections.inside _ _ w,KSSections.inside _ _ j] at d'
    exact d'
  rintro ⟨O,e,m,a,z⟩
  exact (scalarRestrict k e a f).symm.trans
    ((congrArg (coefficient k a) z).trans (scalarRestrict k m a g))

end
end KSStem