import KSFullNativeSaturation

namespace KSNative
open Filter Topology KSProjection KSRegular KSDown KSRestrict
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSRegular (Model)
open TopologicalSpace (Opens)
open KSTranslate (Transport)
open KSLevel (Weight)
open KSPlane (Δ shift)
open KSPin (defined)
open KSInvariant (functions cut)
variable {M W : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]
    {S : Model M} {A : Weight M} {X : V → M →+ M} {F : Transport M}
    {k : Fin 6} {Ω Ψ Θ : Domain} {u : Stage S A X F} {q : V → M →ₗ[ℂ] W}
    {i : ℤ}
variable {H : Set V} {G : Transport W}

variable (h : ModelAt S A i F q H G) {g : above k Ω → W}

include h in
theorem extension (u : Stage S A X F) (v : Native H G k Ω g) :
    extendsAt k u q i Ω g := by
  intro y b
  obtain ⟨p,rfl⟩ := KSProjection.onto k y
  obtain ⟨r,t,a⟩ := v.regular p (membership.mpr b)
  obtain ⟨x,d,m⟩ := h.lift p r t
  obtain ⟨L,n,s,f⟩ := KSStem.onBase k u (KSPin.mk d)
  have l := (KSPin.eq (h:=KSStem.allowed (membership.mpr n) s.val) (t:=d)).mp f
  have z₁ : ∀ᶠ z in 𝓝 p, z ∈ above k Ω :=
    (above k Ω).isOpen.mem_nhds (membership.mpr b)
  have z₂ : ∀ᶠ z in 𝓝 p, z ∈ above k L :=
    (above k L).isOpen.mem_nhds (membership.mpr n)
  obtain ⟨O,w,r'⟩ := KSFibre.shrink (z₁.and (z₂.and (a.and (m.and l))))
  have e : O ≤ above k Ω := fun z m => (r' z m).1
  have t' : O ≤ above k L := fun z m => (r' z m).2.1
  refine ⟨image k O,project O e,⟨p,w,rfl⟩,KSDown.restrict (project O t') s,
    saturate h v s O e t' ?_ _ _⟩
  intro z j
  obtain ⟨_,u',v',g',a'⟩ := r' z j
  rw [KSSections.inside _ _ u'] at a'
  by_cases o : z ∈ H
  · exact (v' (e j) o).trans (((g' o).symm).trans (congrArg (q z) a'.symm))
  exact (v.vanishes ⟨z,e j⟩ o).trans (h.zero z o _).symm

theorem description (u : Stage S A X F) (h : ModelAt S A i F q H G) :
    g ∈ values k u q i Ω ↔ Native H G k Ω g :=
  ⟨extraction h,extension h u⟩

end
end KSNative