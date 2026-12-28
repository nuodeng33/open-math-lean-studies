module

public import StructureCompetition.SignedGluing.FiveTrace

/-!
# Propagation of the common center

FIVE-JOINT.md §1. Row 23 of a centered leading readout kills the
slope of the second product and therefore row seven of the octic.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {f g : ℝ[X]} {V : Reg}

theorem FiveTrace.aligned (A : FiveTrace V) :
    A.output ≤ alignedRows 6 A.data.slope := by
  apply augment_le (aligned_lower A.data.bound (by decide))
  rcases A.shape with ⟨ht,_,_⟩|⟨ht,h⟩
  · have h := A.data.fourth_twelve A.eight ht
    exact aligned_mul (i:=3) (j:=3) (by decide) (by decide) (h A.left) (h A.right)
  have q := A.data.fourth_sixteen ht
  rcases h with h|h
  · exact aligned_mul (i:=4) (j:=2) (by decide) (by decide)
      (q A.left) (A.data.low8 A.right h.2)
  exact aligned_mul (i:=2) (j:=4) (by decide) (by decide)
    (A.data.low8 A.left h.1) (q A.right)

theorem FiveTrace.center (A : FiveTrace V) (hf : f ∈ A.output)
    (ht : f.coeff 24 = 1) (hc : f.coeff 23 = 0) : A.data.slope = 0 := by
  have ha := (aligned_iff.mp (A.aligned hf)).2
  change f.coeff 23=((6:ℕ):ℝ)*A.data.slope*f.coeff 24 at ha
  rw [ht,hc] at ha
  push_cast at ha
  linarith only [ha]

theorem FiveReadout.center (h : FiveReadout f g)
    (ht : f.coeff 24 = 1) (hc : f.coeff 23 = 0) : g.coeff 7 = 0 := by
  obtain ⟨_,A,hf,hg⟩ := h.trace
  have ha := (aligned_iff.mp (A.data.low8 hg h.2.1)).2
  rw [A.center hf ht hc,mul_zero,zero_mul] at ha
  exact ha

end
end StructureCompetition.SignedGluing
