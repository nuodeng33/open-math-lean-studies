module

public import StructureCompetition.SignedGluing.Endpoints

/-!
# The two individual signed tests at opposite positions

SIGNED-GLUING.md §3. The left endpoint is an exact marked readout
at the target prefix. Move only the octic third row for the right
endpoint, retaining the whole interpolated coordinate vector.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {r a b c : ℝ} {σ : Bool}

theorem at_signed_endpoint (h : Small r a b) (hc : |c| ≤ 1) (hs : 0 ≤ orient σ c)
    (t : ℝ) (hm : ∃ q, arcRows (movedPanel r a b c) t =
      rowsVector (sqRows (examplePrefix (c*r^2)) q)) :
    sampleAtPosition t (instanceAt r a b c) ∈ signedImage σ := by
  let P := examplePrefix (c*r^2)
  have hh : P.h ≠ 0 := box_nonzero (h.in_box hc)
  have he := (panel_mark hh (upperData r (displacement r a b))
    (lowerData r (1/2) (tilt r a b)) t).mpr hm
  have ho : overPrefix P (sampleAtPosition t (instanceAt r a b c)) :=
    ⟨_,P.H,he,by simp,rfl⟩
  apply ho.signed
  have hx : orient σ (c*r^2) = orient σ c * r^2 := by cases σ <;> simp [orient]
  unfold P
  rw [example_eta,hx]
  exact mul_nonneg hs (sq_nonneg r)

theorem Small.left_test (h : Small r a b) (hs : 0 ≤ orient σ a) :
    sampleAtPosition (-1) (signedParams r a b) ∈ signedImage σ := by
  exact at_signed_endpoint h h.left hs _ (by rw [left_six];exact left_real h.pos _)

theorem Small.right_test (h : Small r a b) (hs : 0 ≤ orient σ b) :
    sampleAtPosition 1 (instanceAt r a b b) ∈ signedImage σ := by
  exact at_signed_endpoint h h.right hs _ (by rw [right_six];exact right_real h.pos _)

end
end StructureCompetition.SignedGluing
