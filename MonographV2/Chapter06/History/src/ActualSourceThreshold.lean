import SourceNormals
namespace MF25.ChapterSix.HistoryJets.Oriented
open Set Filter Metric MF25.ChapterSix.Quartic
open scoped Topology
noncomputable section
theorem present_of_source {h:Upper} {s:NormalLine} (hs: enc h s ∈ sourceNormals) : present h s :=
  fun v hv => (raw_closed_iff_source_normal h v).mpr ⟨s,hs,hv⟩
theorem source_test_tolerance (h:Upper) (a b η:ℝ) (hη:0≤η) :
    infDist (atPlane h (a,b)) (closure rawTilted) ≤ η ↔
    ∃ k:Upper, ∃ s:NormalLine, enc k s∈sourceNormals ∧ upperSq h k≤η^2 ∧
      intervalTest s a b (Real.sqrt (η^2-upperSq h k)) := by
  constructor
  · intro hx
    obtain ⟨y,hy,hd⟩ := isClosed_closure.exists_infDist_eq_dist
      (show (closure rawTilted).Nonempty from ⟨_,subset_closure (tilted_anchor 0)⟩) (atPlane h (a,b))
    obtain ⟨k,v,rfl⟩ := atPlane_cover y
    obtain ⟨s,hs,hv⟩ := (raw_closed_iff_source_normal k v).mp hy
    have hcost : upperSq h k + (errLine s (a,b))^2 ≤ η^2 := by
      rw [hd] at hx
      exact (add_le_add_right (normal_lower (w:=(a,b)) s hv) _).trans
        (by rw [←atPlane_sq];exact pow_le_pow_left₀ dist_nonneg hx 2)
    have hu : upperSq h k≤η^2 := by linarith only [hcost,sq_nonneg (errLine s (a,b))]
    refine ⟨k,s,hs,hu,(interval_iff ..).mpr ?_⟩
    apply (Real.le_sqrt (abs_nonneg _) (sub_nonneg.mpr hu)).mpr
    rw [sq_abs];linarith only [hcost]
  · rintro ⟨k,s,hs,hu,hit⟩
    exact (actual_interval_tolerance h a b η hη).mpr ⟨k,s,present_of_source hs,hu,hit⟩
theorem source_interval_components (h:Upper) (b η:ℝ) (hη:0≤η)
    (hno : ¬ ∃ k s, enc k s∈sourceNormals ∧ s.a=0 ∧ upperSq h k≤η^2 ∧
                   |s.b*b-s.c|≤Real.sqrt (η^2-upperSq h k))
    (z : (sourceNormals ∩ nonhorizontal h η : Set Data)) :
    let I := ⋃ t∈connectedComponent z, testedInterval h b η t.val
    IsClosed I ∧ I.OrdConnected := by
  apply source_component_is_closed_interval isClosed_closure h b η hη _ z
  intro k s hm _ ho hu hh
  exact hno ⟨k,s,hm,ho,hu,hh⟩
#print axioms source_test_tolerance
#print axioms source_interval_components
end
end MF25.ChapterSix.HistoryJets.Oriented
