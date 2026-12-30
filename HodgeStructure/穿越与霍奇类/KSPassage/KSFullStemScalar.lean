import KSFullStemOpen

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

def ringAt (h : p ∈ O) : KSSections.ring O →+* R p where
  toFun f := scalarOf (f.property p h)
  map_zero' := by
    change _ = scalarOf (KSRegular.scalar 0)
    apply scalarEq.mpr
    filter_upwards [O.isOpen.mem_nhds h] with z t
    exact KSSections.inside O _ t
  map_one' := by
    change _ = scalarOf (KSRegular.scalar 1)
    apply scalarEq.mpr
    filter_upwards [O.isOpen.mem_nhds h] with z t
    exact KSSections.inside O _ t
  map_add' a b := by
    change _ = scalarOf ((a.property p h).add (b.property p h))
    apply scalarEq.mpr
    filter_upwards [O.isOpen.mem_nhds h] with z t
    rw [Pi.add_apply,KSSections.inside O _ t,KSSections.inside O _ t,KSSections.inside O _ t]
    rfl
  map_mul' a b := by
    change _ = scalarOf ((a.property p h).mul (b.property p h))
    apply scalarEq.mpr
    filter_upwards [O.isOpen.mem_nhds h] with z t
    rw [Pi.mul_apply,KSSections.inside O _ t,KSSections.inside O _ t,KSSections.inside O _ t]
    rfl

theorem ringSmaller {L : Open} (m : L ≤ O) (h : p ∈ L) (f : KSSections.ring O) :
    ringAt h (KSSections.restrictScalar m f)=ringAt (m h) f := by
  change scalarOf ((KSSections.restrictScalar m f).property p h)=scalarOf (f.property p (m h))
  apply scalarEq.mpr
  filter_upwards [L.isOpen.mem_nhds h] with z t
  rw [KSSections.inside _ _ t,KSSections.inside _ _ (m t)]
  rfl

theorem ringNear (x : R p) :
    ∃ O : Open, ∃ h : p ∈ O, ∃ f : KSSections.ring O, ringAt h f=x := by
  obtain ⟨f,d,rfl⟩ := presents x
  obtain ⟨L,t,b⟩ := KSFibre.shrink d
  have r : (fun y : L => f y.val) ∈ KSSections.ring L := by
    intro z g
    have v : germ z f := by
      filter_upwards [L.isOpen.mem_nhds g] with y h
      exact b y h
    apply v.congr
    filter_upwards [L.isOpen.mem_nhds g] with y a
    exact (KSSections.inside L (fun y => f y.val) a).symm
  refine ⟨L,t,⟨_,r⟩,?_⟩
  change scalarOf (r p t) = scalarOf d
  apply scalarEq.mpr
  filter_upwards [L.isOpen.mem_nhds t] with y h
  exact KSSections.inside L (fun y => f y.val) h

end
end KSStem