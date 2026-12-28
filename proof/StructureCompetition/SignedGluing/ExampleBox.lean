module

public import StructureCompetition.SignedGluing.Parameters

/-!
# A fixed compact range of admissible individual tests

SIGNED-GLUING.md §3. Keep the high-row parameter away from the
only singular prefix value. The box includes both individually adjusted
prefixes as well as the common target.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def exampleBox : Set Params :=
  Set.Icc (-(1/4)) (1/4) ×ˢ Metric.closedBall (0 : ℝ × ℝ × ℝ × ℝ) 2

def testBox := sampleAtPosition (-1) '' exampleBox ∪ sampleAtPosition 1 '' exampleBox

theorem example_compact : IsCompact exampleBox :=
  isCompact_Icc.prod (isCompact_closedBall _ _)

theorem test_compact : IsCompact testBox := by
  have h (t : ℝ) : Continuous (sampleAtPosition t) :=
    continuous_iff_continuousAt.mpr fun x => (sample_smooth t x).continuousAt
  exact (example_compact.image (h _)).union (example_compact.image (h _))

variable {r a b c : ℝ}

theorem Small.in_box (h : Small r a b) (hc : |c| ≤ 1) :
    instanceAt r a b c ∈ exampleBox := by
  refine ⟨abs_le.mp ((h.residue_le hc).trans h.cap),?_⟩
  change (r,displacement r a b,1/2,SignedGluing.tilt r a b) ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ × ℝ) 2
  have hl := abs_le.mp h.tilt
  simp only [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,
    Real.norm_eq_abs,abs_of_pos h.pos]
  refine ⟨by linarith only [h.cap],h.offset.trans (by linarith only [h.cap]),
    by norm_num,?_⟩
  rw [abs_le]
  constructor <;> linarith only [hl.1,hl.2,h.cap]

theorem box_nonzero {x : Params} (hx : x ∈ exampleBox) : (examplePrefix x.1).h ≠ 0 := by
  have ht : -(1/4) ≤ x.1 := hx.1.1
  rw [example_h]
  linarith only [ht]

theorem box_test {x : Params} (hx : x ∈ exampleBox) (t : ℝ) :
    TestPoint (examplePrefix x.1) (sampleAtPosition t x) := by
  have hh := box_nonzero hx
  have h := example_weak hh x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  exact test_at h.standard h.first h.second hh (by simp) t

theorem test_domain : ∀ x ∈ testBox, domain x := by
  rintro _ (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
  · exact ⟨_,box_test hx (-1)⟩
  exact ⟨_,box_test hx 1⟩

end
end StructureCompetition.SignedGluing
