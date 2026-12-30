import KSFullNativeSection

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
theorem extraction (e : extendsAt k u q i Ω g) : Native H G k Ω g := by
  constructor
  · intro z v
    obtain ⟨L,m,n,x,b⟩ := e (planeMap k z.val) z.property
    exact (congrFun b ⟨z.val,n⟩).trans (h.zero _ v _)
  · intro a z
    obtain ⟨L,m,n,x,b⟩ := e (planeMap k z.val) z.property
    let w : above k L := ⟨z.val,n⟩
    have t : reads q x (deck a w)=G a z.val (reads q x w) := by
      rw [reads,reads,x.property]
      exact h.compatible a z.val _
    exact (congrFun b (deck a w)).trans (t.trans (congrArg (G a z.val) (congrFun b w).symm))
  intro p v
  obtain ⟨L,m,n,x,b⟩ := e (planeMap k p) v
  obtain ⟨r,s,f⟩ := h.read p _ (KSStem.allowed (membership.mpr n) x.val)
  refine ⟨r,s,?_⟩
  filter_upwards [f,(above k L).isOpen.mem_nhds (membership.mpr n)] with z d t a l
  refine (congrFun b ⟨z,t⟩).trans ?_
  have v' := d l
  rw [KSSections.inside _ _ t] at v'
  exact v'

end
end KSNative