import KSFullPinCompose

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

theorem allowed (h : p ∈ O) (f : degree O S A i) :
    defined p S A i (KSSections.extend O f.val) := by
  filter_upwards [O.isOpen.mem_nhds h] with z t
  refine ⟨?_,f.property.2 z t⟩
  rw [KSSections.inside O _ t]
  exact f.property.1 _

def germOf (h : p ∈ O) (f : degree O S A i) := mk (allowed h f)

theorem germHere (h : p ∈ O) (f : degree O S A i) :
    value (germOf h f) = f.val ⟨p,h⟩ := by
  rw [germOf,valMk,KSSections.inside O _ h]

theorem smaller {L : Open} (m : L ≤ O) (h : p ∈ L) (f : degree O S A i) :
    germOf h (KSSections.restrict m f)=germOf (m h) f := by
  apply KSPin.eq.mpr
  filter_upwards [L.isOpen.mem_nhds h] with z t
  rw [KSSections.inside _ _ t,KSSections.inside _ _ (m t)]
  rfl

theorem near (x : piece p S A i) :
    ∃ O : Open, ∃ h : p ∈ O, ∃ f : degree O S A i, germOf h f=x := by
  obtain ⟨f,d,rfl⟩ := present x
  obtain ⟨L,t,b⟩ := KSFibre.shrink d
  have r : (fun y : L => f y.val) ∈ degree L S A i := by
    refine ⟨fun y => (b _ y.property).1,?_⟩
    intro z g
    apply S.equal (b z g).2
    filter_upwards [L.isOpen.mem_nhds g] with w h
    exact (KSSections.inside L (fun y => f y.val) h).symm
  refine ⟨L,t,⟨_,r⟩,?_⟩
  apply KSPin.eq.mpr
  filter_upwards [L.isOpen.mem_nhds t] with y h
  exact KSSections.inside L (fun y => f y.val) h

end
end KSStem