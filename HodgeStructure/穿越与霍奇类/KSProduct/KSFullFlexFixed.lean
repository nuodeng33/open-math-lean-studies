import KSFullFlexVary

namespace KSFlex
open CategoryTheory Opposite Filter Topology KSOctet
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPatch (D W)
open KSProjection (Domain)
open KSDeck (V planeMap)
open KSStem (coefficient)
open KSPin (R)
open scoped Classical
variable (b : Bool) {Ω Ψ : Opened} {O L : Domain}
variable (k : Fin 6) (p : V) (y : W)

theorem scalarValue (h : planeMap k p ∈ O) (f : KSInvariant.functions O) :
    KSPin.evaluate p (coefficient k h f)=f.val ⟨planeMap k p,h⟩ := by
  let r := KSInvariant.includeAt k O f
  exact (KSPin.valueOf (r.property p h)).trans (KSSections.inside _ _ h)

theorem simple (h : planeMap k p ∈ O) (f : KSInvariant.functions O) (c : ℂ)
    (t : ∀ z, f.val z=c) : coefficient k h f = KSPin.const p c := by
  let r := KSInvariant.includeAt k O f
  change KSPin.scalarOf (r.property p h)=KSPin.scalarOf (KSRegular.scalar c)
  apply KSPin.scalarEq.mpr
  filter_upwards [(KSProjection.above k O).isOpen.mem_nhds
    (KSProjection.membership.mpr h)] with z e
  exact (KSSections.inside _ _ e).trans (t _)

variable (l : Fin 6) (q : V)

def base := place b k p (KSProjection.frame l q)

theorem fixed (h : base b k p l q ∈ Ω) : planeMap l q ∈ side (!b) Ω :=
  ⟨base b k p l q,h,other b _ _⟩

theorem atFixed (h : base b k p l q ∈ Ω) (f : KSInvariant.functions (side (!b) Ω)) :
    atSlice b k p (KSProjection.frame l q) h (includeAt (!b) Ω f) =
      KSPin.const p (KSPin.evaluate q (coefficient l (fixed b k p l q h) f)) := by
  rw [scalarValue]
  apply simple k p (O:=slice b (KSProjection.frame l q) Ω) h
  intro z
  exact congrArg f.val (Subtype.ext (other b _ _))

end
end KSFlex