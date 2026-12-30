import KSFullProjectionCover

namespace KSProjection
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSPlane (Δ shift)
open KSPatch (D W)
open KSOuter
open KSSections (Open)
variable {k s t : Fin 6}

variable {Ω : Domain} {U : Open} (h : Sheet k Ω U)

def Sheet.coords (x : above k Ω) : Δ × U :=
  Classical.choose (h.decompose x).exists

theorem Sheet.coordsEq (x : above k Ω) :
    deck (h.coords x).1 (h.up (h.coords x).2) = x :=
  Classical.choose_spec (h.decompose x).exists

theorem Sheet.label (a : Δ) (z : U) :
    h.coords (deck a (h.up z)) = (a,z) :=
  (h.decompose _).unique (h.coordsEq _) rfl

theorem Sheet.center (z : U) : h.coords (h.up z) = (0,z) := by
  have e : deck 0 (h.up z)=h.up z := Subtype.ext (KSPlane.shiftZero _)
  exact e ▸ h.label 0 z

theorem Sheet.pointBelow (x : above k Ω) :
    point k (h.up (h.coords x).2) = point k x :=
  (same (h.coords x).1 (h.up (h.coords x).2)).symm.trans
    (congrArg (point k) (h.coordsEq x))

theorem Sheet.localFormula (a : Δ) {x : V} (p : x ∈ above k Ω)
    (q : shift (-a) x ∈ U) :
    h.coords ⟨x,p⟩ = (a,⟨shift (-a) x,q⟩) := by
  apply (h.decompose _).unique (h.coordsEq _)
  apply Subtype.ext
  change shift a (shift (-a) x) = x
  rw [←KSPlane.shiftPlus,neg_add_cancel,KSPlane.shiftZero]

theorem Sheet.preimage (x : above k Ω) :
    shift (-(h.coords x).1) x.val ∈ U := by
  have e : shift (h.coords x).1 (h.coords x).2.val = x.val :=
    congrArg Subtype.val (h.coordsEq x)
  have m := congrArg (shift (-(h.coords x).1)) e
  rw [←KSPlane.shiftPlus,add_neg_cancel,KSPlane.shiftZero] at m
  exact m ▸ (h.coords x).2.property

end
end KSProjection