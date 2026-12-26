import TiltedClosure
namespace MF25.ChapterSix.HistoryJets
open Polynomial Set MF25.ChapterSix.Quartic Filter Metric
open scoped Topology
noncomputable section

def anchor (support : Nat) : Params := fun g i d =>
  if (g = 9 ∧ i = 0 ∧ d = 56) ∨ (g = 7 ∧ i = 0 ∧ d = support) then 1 else 0
theorem anchor_quad (h : Nat) : quad (anchor h) = (X:Pol)^2 := by simp [quad,anchor]; ring
theorem anchor_quart (h : Nat) : quart (anchor h) = (X:Pol)^4 := by
  simp [quart,affine,anchor_quad,anchor]
  ring
namespace Anchor35
open Path35
theorem at8 : p8 (anchor 12) = (X:Pol)^8 := by
  norm_num [p8,l3,r3,anchor_quad,anchor_quart,anchor]
  ring
theorem at12 : p12 (anchor 12) = (X:Pol)^12 := by
  norm_num [p12,l4,r4,anchor_quad,anchor_quart,at8,anchor]
  ring
theorem at24 : p24 (anchor 12) = (X:Pol)^24 := by
  norm_num [p24,l5,r5,anchor_quad,anchor_quart,at8,at12,anchor]
  ring
theorem at48 : p48 (anchor 12) = (X:Pol)^48 := by
  norm_num [p48,l6,r6,anchor_quad,anchor_quart,at8,at12,at24,anchor]
  ring
theorem at36 : p36 (anchor 12) = (X:Pol)^36 := by
  norm_num [p36,l7,r7,anchor_quad,anchor_quart,at8,at12,at24,at48,anchor]
  ring
theorem at56 : p56 (anchor 12) = (X:Pol)^56 := by
  norm_num [p56,l8,r8,anchor_quad,anchor_quart,at8,at12,at24,at48,at36,anchor]
  ring
theorem endpoint : Path35.output (anchor 12) = (X:Pol)^56 := by norm_num [Path35.output,at56,anchor]
end Anchor35
namespace Anchor32
open Tilt32
theorem at6 : p6 (anchor 8) = (X:Pol)^6 := by
  norm_num [p6,anchor_quad,anchor_quart,anchor]
  ring
theorem at8 : p8 (anchor 8) = (X:Pol)^8 := by
  norm_num [p8,anchor_quad,anchor_quart,at6,anchor]
  ring
theorem at16 : p16 (anchor 8) = (X:Pol)^16 := by
  norm_num [p16,anchor_quad,anchor_quart,at6,at8,anchor]
  ring
theorem at32 : p32 (anchor 8) = (X:Pol)^32 := by
  norm_num [p32,anchor_quad,anchor_quart,at6,at8,at16,anchor]
  ring
theorem at24 : p24 (anchor 8) = (X:Pol)^24 := by
  norm_num [p24,anchor_quad,anchor_quart,at6,at8,at16,at32,anchor]
  ring
theorem at56 : p56 (anchor 8) = (X:Pol)^56 := by
  norm_num [p56,anchor_quad,anchor_quart,at6,at8,at16,at32,at24,anchor]
  ring
theorem endpoint : Tilt32.output (anchor 8) = (X:Pol)^56 := by norm_num [Tilt32.output,at56,anchor]
end Anchor32

def zeroHigh : Base := projectBase ((X:Pol)^56)
theorem tilted_anchor (a : ℝ) : pair zeroHigh a ∈ rawTilted := by
  refine ⟨.t32,shift (anchor 8) a, ?_, ?_⟩
  · rw [tilt_shift]
    change normalized (Tilt32.output (anchor 8) + C a * quart (anchor 8))
    rw [Anchor32.endpoint, anchor_quart]
    norm_num [normalized,coeff_X_pow]
  · rw [tilt_shift,project_add_quart]
    change project (Tilt32.output (anchor 8)) + rise (a • slopeDir (anchor 8)) = pair zeroHigh a
    rw [Anchor32.endpoint]
    have hproj : project ((X:Pol)^56) = pair zeroHigh 0 := by
      simp [project,zeroHigh,coeff_X_pow]
    have hs : slopeDir (anchor 8) = (1,0) := by simp [slopeDir,anchor_quart,coeff_X_pow]
    rw [hproj,hs]
    change pair (zeroHigh+(a*0) • eB) ((0:ℝ)+a*1) = _
    simp

theorem horizontal_anchor : zeroHigh ∈ horizontalBases := by
  refine ⟨project ((X:Pol)^56),?_,rfl⟩
  refine ⟨.h35,anchor 12,?_,?_⟩
  · change normalized (Path35.output (anchor 12))
    rw [Anchor35.endpoint]
    norm_num [normalized,coeff_X_pow]
  · change project (Path35.output (anchor 12)) = _
    rw [Anchor35.endpoint]

def jointBoundary56 : Set Full := closure (rawHorizontal ∪ rawTilted)
theorem normalized_degree56_error (x : Base) :
    (⨆ a : ℝ, infDist (pair x a) jointBoundary56) =
    min (infDist x (closure horizontalBases)) (⨆ a : ℝ, infDist (pair x a) (closure rawTilted)) := by
  rw [jointBoundary56, closure_union, horizontal_closed_image]
  apply quartic_error
  · exact ⟨zeroHigh, subset_closure horizontal_anchor⟩
  · exact ⟨pair zeroHigh 0,subset_closure (tilted_anchor 0)⟩
  · refine ⟨dist x zeroHigh, ?_⟩
    rintro _ ⟨a,rfl⟩
    rw [←dist_same_height x zeroHigh a]
    exact infDist_le_dist_of_mem (subset_closure (tilted_anchor a))

#print axioms Anchor35.endpoint
#print axioms Anchor32.endpoint
#print axioms tilted_anchor
#print axioms normalized_degree56_error

end
end MF25.ChapterSix.HistoryJets
