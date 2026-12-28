import BandSets
import LongitudeRadial
namespace Chapter10.WeakJacobian.Paper.Pert.Bands
open Set Filter Topology
noncomputable section
attribute [local irreducible] orderedHeight
theorem true_cap_bounds (G:Fin 35→circleSet 1→ℝ)(cont:∀ i,Continuous (G i)):
    ∃ M:ℝ,(∀ p:circleSet 1×ℝ,M<p.2→p∈bandSet G (.inl true)) ∧
          (∀ p:circleSet 1×ℝ,M< -p.2→p∈bandSet G (.inl false)) :=by
  let _ : CompactSpace (circleSet 1):=isCompact_iff_compactSpace.mp unit_circle_compact
  obtain ⟨a,ah⟩:=(isCompact_range (orderedHeight_continuous G cont lastIndex)).bddAbove
  obtain ⟨b,bh⟩:=(isCompact_range (orderedHeight_continuous G cont firstIndex)).bddBelow
  refine ⟨max a (-b),fun p lt=>?_,fun p lt=>?_⟩
  · exact (ah ⟨p.1,rfl⟩).trans_lt ((le_max_left ..).trans_lt lt)
  · change p.2<orderedHeight G firstIndex p.1
    have h:=bh (show orderedHeight G firstIndex p.1∈Set.range (orderedHeight G firstIndex) from ⟨p.1,rfl⟩)
    have e:= (le_max_right a (-b)).trans_lt lt
    linarith
#print axioms true_cap_bounds
end
end Chapter10.WeakJacobian.Paper.Pert.Bands
