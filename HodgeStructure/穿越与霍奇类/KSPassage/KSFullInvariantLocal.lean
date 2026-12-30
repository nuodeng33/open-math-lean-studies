import KSFullInvariantEquivariance

namespace KSInvariant
open Filter Topology KSProjection
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSPlane (Δ shift)
open KSPatch (D W)
open KSOuter
open KSSections (Open)
open scoped Classical
variable {k : Fin 6} {Ω Ψ : Domain} {U : Open}

variable (h : Sheet k Ω U)

def continueOn (f : KSSections.ring U) : KSSections.ring (above k Ω) :=
  ⟨fun x => f.val (h.coords x).2,by
    intro z p
    let x : above k Ω := ⟨z,p⟩
    let a := (h.coords x).1
    have q : shift (-a) z ∈ U := h.preimage x
    apply (KSRegular.germ.pre (KSPlane.shiftAnalytic (-a)) (f.property _ q)).congr
    filter_upwards [(above k Ω).isOpen.mem_nhds p,
      (KSPlane.shiftAnalytic (-a)).continuous.continuousAt.preimage_mem_nhds
        (U.isOpen.mem_nhds q)] with y r d
    have c : shift (-a) y ∈ U := d
    rw [Function.comp_apply,KSSections.inside U _ c,KSSections.inside _ _ r,
        h.localFormula a r c]⟩

theorem chartSurjective : Function.Surjective (chartRing h) := by
  intro f
  have e (a : Δ) (x : above k Ω) : (continueOn h f).val (deck a x) = (continueOn h f).val x :=
    by
      have e := congrArg Prod.snd (shifted h a x)
      exact congrArg f.val e
  obtain ⟨g,v,_⟩ := recover e
  refine ⟨g,?_⟩
  apply Subtype.ext
  funext z
  exact (congrFun (congrArg Subtype.val v) (h.up z)).trans
    (congrArg f.val (congrArg Prod.snd (h.center z)))

def chartEquiv : functions Ω ≃+* KSSections.ring U :=
  RingEquiv.ofBijective (chartRing h) ⟨chartInjective h,chartSurjective h⟩

theorem extendScalar (f : KSSections.ring U) :
    KSSections.restrictScalar h.bound (includeAt k Ω ((chartEquiv h).symm f)) = f :=
  (chartEquiv h).apply_symm_apply f

end
end KSInvariant