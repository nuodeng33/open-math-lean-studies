module

public import StructureCompetition.Intrinsic.ProperMinimum

/-! The positive output restriction is an open map into the specified target subtype. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

open RealProjection SemiGeometry
variable {P ι : Type} [TopologicalSpace P] {E Y : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {e : P → E} {f : P → Y}
  {M : Set P} {L : Set Y}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y] [NormedSpace ℝ Y] in
theorem Realizes.positive_open_map {c : HeightRule P ι} {k : ℕ}
    (h : Realizes e f M L c k) (hm : MapsTo f M L) :
    IsOpenMap (fun z : c.positive k => (⟨f (c.project k z.val),
      hm (h.image.subset ⟨z.val,z.property,rfl⟩)⟩ : L)) := by
  intro V hv
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨U,hu,sub⟩ := (mem_nhds_subtype _ _ _).mp (hv.mem_nhds hz)
  have hit := h.open_output z.val z.property U hu
  obtain ⟨W,hw,hz',incl⟩ := mem_nhdsWithin.mp hit
  apply mem_of_superset ((hw.preimage continuous_subtypeVal).mem_nhds
    (show (⟨f (c.project k z.val),hm (h.image.subset ⟨z.val,z.property,rfl⟩)⟩ : L) ∈
      Subtype.val ⁻¹' W from hz'))
  intro y hy
  obtain ⟨v,⟨hU,hv'⟩,eq⟩ := incl (show y.val ∈ W ∩ L from ⟨hy,y.property⟩)
  exact ⟨⟨v,hv'⟩,sub hU,Subtype.ext eq⟩

end
end StructureCompetition.Intrinsic
