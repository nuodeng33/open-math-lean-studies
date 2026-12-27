import SevenOriginalNormalizedDirection
import SevenAnchorPartitionLaw
open MeasureTheory Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 1500000

/-- Actual direction reconstructed from every true original maximizing
anchor region lies in the original normalized coefficient cube. The
maximizing sign is exactly unit magnitude, all other coordinates strict. -/
theorem originalSignedDirection_unitCube (a:Fin 37) (σ:ℝ) (hσ:|σ|=1) (y:Fin 37→ℝ)
    (hy:y∈originalAnchorRegion originalSevenWeight a σ) :
    ∀ i:Fin 37, |originalSignedDirection a σ (normalizedTail (reindexedSevenWeight a)
       (sevenAnchorPermutation a y)) i|≤1 := by
  let w:=reindexedSevenWeight a
  let y':=sevenAnchorPermutation a y
  have hreg:y'∈anchorChartRegion w σ:=by
    rw [originalAnchorRegion_is_preimage] at hy
    exact hy
  rw [←anchorChart_image_exact w σ hσ (reindexedSevenWeight_pos a 0)] at hreg
  obtain ⟨x,hx,he⟩:=hreg
  have hpos:0<x 0 := (show x 0∈Ioc (0:ℝ) 1 by simpa [anchorChartRanges] using Set.mem_univ_pi.mp hx 0).1
  have hz:∀ i:Fin 36,|normalizedTail w y' i|≤1 := by
    intro i
    rw [←he,normalizedTail_chart w σ hσ (reindexedSevenWeight_pos a 0) x hpos]
    have hi:x i.succ∈Ioo (-1:ℝ) 1:=by
      simpa [anchorChartRanges,Fin.succ_ne_zero] using Set.mem_univ_pi.mp hx i.succ
    exact (abs_lt.mpr hi).le
  have hj:∀ j:Fin 37, |originalJoin (σ,normalizedTail w y') j|≤1 := by
    intro j
    refine Fin.cases ?_ (fun i=>?_) j
    · change |Fin.insertNth (α:=fun _ : Fin 37=>ℝ) (0:Fin 37) σ (normalizedTail w y') 0|≤1
      rw [Fin.insertNth_apply_same,hσ]
    · change |Fin.insertNth (α:=fun _ : Fin 37=>ℝ) (0:Fin 37) σ (normalizedTail w y') i.succ|≤1
      have hh:=Fin.insertNth_apply_succAbove (α:=fun _ : Fin 37=>ℝ) (0:Fin 37) σ (normalizedTail w y') i
      rw [Fin.zero_succAbove] at hh
      rw [hh]
      exact hz i
  intro i
  unfold originalSignedDirection
  rw [sevenAnchorPermutation_apply]
  exact hj _

#print axioms originalSignedDirection_unitCube
end
end ChapterSixVolume
