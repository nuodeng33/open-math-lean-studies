module
public import Ch6Upper.Plane56CanonicalLift
public import Ch6Upper.Plane56LiftAll
public import Hist56.PhysicalChain

@[expose] public section

/-! Both exterior rays lie in the original tilted image. No bound on the
size of a program is assumed. In particular the same compact interval
works for the entire bounded family of 51-coordinate bases. -/
namespace Ch6Upper.Plane56.QuarticLine
open Set Metric Polynomial JetWords.LowPlane MultiplicationBudget
open MF25.ChapterSix.Quartic MF25.ChapterSix.HistoryJets
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000

theorem exterior_image {M : ℝ} (hm : 0 ≤ M) (x : Base)
    (hx : ∀ i, |x i| ≤ M) (a : ℝ) (ha : cutoff M < |a|) :
    pair x a ∈ rawTilted := by
  obtain ⟨hs,hb⟩ := large_quartic hm x hx a ha
  exact trace_on_line (regular_three_coordinates (centered x a) hs hb).1

theorem same_compact_interval {M : ℝ} (hm : 0 ≤ M) (x : Base)
    (hx : ∀ i, |x i| ≤ M) :
    ∃ a ∈ Icc (-(cutoff M)) (cutoff M),
      infDist (pair x a) (closure rawTilted) = eL56 x := by
  apply eL56_attained_of_exterior (S := {y : Base | ∀ i, |y i| ≤ M})
    (R:=cutoff M) (by unfold cutoff; positivity) _ x hx
  exact fun y hy a ha => subset_closure (exterior_image hm y hy a ha)

theorem pointwise_joint (x : Base) (a : ℝ) :
    infDist (pair x a) jointBoundary56 =
      min (eH56 x) (infDist (pair x a) (closure rawTilted)) := by
  have hH : (closure horizontalBases).Nonempty := ⟨zeroHigh,subset_closure horizontal_anchor⟩
  have hC : (cyl (closure horizontalBases)).Nonempty := ⟨pair zeroHigh 0,subset_closure horizontal_anchor⟩
  have hL : (closure rawTilted).Nonempty := ⟨_,subset_closure (tilted_anchor 0)⟩
  rw [jointBoundary56,closure_union,horizontal_closed_image,eH56,
    ←cylinder_error _ hH x a]
  apply le_antisymm
  · exact le_min (infDist_le_infDist_of_subset subset_union_left hC)
      (infDist_le_infDist_of_subset subset_union_right hL)
  · apply (le_infDist (hC.mono subset_union_left)).2
    rintro w (hw|hw)
    · exact (min_le_left _ _).trans (infDist_le_dist_of_mem hw)
    · exact (min_le_right _ _).trans (infDist_le_dist_of_mem hw)

theorem unit_box_maximizer :
    ∃ x ∈ unitBox56, ∃ a ∈ Icc (-(cutoff 1)) (cutoff 1),
      IsGreatest ((fun y => min (eH56 y) (eL56 y)) '' unitBox56)
        (infDist (pair x a) jointBoundary56) := by
  obtain ⟨x,hx,hmax⟩ := actual_J56_attained
  have h : ∀ i, |x i| ≤ 1 := fun i => abs_le.mpr ((mem_unitBox56 x).mp hx i)
  obtain ⟨a,ha,he⟩ := same_compact_interval zero_le_one x h
  rw [normalized_degree56_error] at hmax
  exact ⟨x,hx,a,ha,by rw [pointwise_joint,he]; exact hmax⟩

#print axioms exterior_image
#print axioms same_compact_interval
#print axioms pointwise_joint
#print axioms unit_box_maximizer
end
end Ch6Upper.Plane56.QuarticLine
