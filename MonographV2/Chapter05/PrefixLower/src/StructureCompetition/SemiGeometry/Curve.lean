module

public import StructureCompetition.SemiGeometry.EndpointSelection

/-! A path from each closure point into the given semialgebraic set. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {S : Set E} {x : E}

theorem curve_selection (h : Semi (fun y => y ∈ S)) (hx : x ∈ closure S) :
    ∃ b > (0:ℝ), ∃ f : ℝ → E, ContinuousOn f (Icc 0 b) ∧ f 0 = x ∧
      ∀ t ∈ Ioc 0 b, f t ∈ S := by
  obtain ⟨b,hb,g,hc,hg⟩ := nearby_family h hx
  let f := fun t => if t = 0 then x else g t
  have h0 : f 0 = x := by simp [f]
  have hf (t) (ht : 0 < t) : f t = g t := by simp [f,ht.ne']
  refine ⟨b,hb,f,?_,h0,fun t ht => by rw [hf t ht.1]; exact (hg t ht).1⟩
  intro t ht V hv
  rw [mem_map,mem_nhdsWithin_iff_eventually]
  rcases ht.1.eq_or_lt with h'|ht'
  · subst t
    rw [h0] at hv
    obtain ⟨r,hr,hh⟩ := gap_small hv
    filter_upwards [gt_mem_nhds hr] with s hs
    intro hs'
    change f s ∈ V
    rcases hs'.1.eq_or_lt with he|he
    · rw [← he,h0]; exact mem_of_mem_nhds hv
    rw [hf s he]
    exact hh _ ((hg s ⟨he,hs'.2⟩).2.trans hs)
  rw [hf t ht'] at hv
  have h' : g ⁻¹' V ∈ 𝓝[Ioc 0 b] t := hc t ⟨ht',ht.2⟩ hv
  filter_upwards [lt_mem_nhds ht',mem_nhdsWithin_iff_eventually.mp h'] with s hs hs'
  intro hs''
  change f s ∈ V
  rw [hf s hs]
  exact hs' ⟨hs,hs''.2⟩

theorem closure_path (h : Semi (fun y => y ∈ S)) (hx : x ∈ closure S)
    {U : Set E} (hU : S ⊆ U) (hu : x ∈ U) : ∃ y ∈ S, JoinedIn U x y := by
  obtain ⟨b,hb,f,hf,h0,hg⟩ := curve_selection h hx
  have h1 := (convex_Icc (𝕜 := ℝ) 0 b).isPathConnected ⟨0,left_mem_Icc.mpr hb.le⟩
  refine ⟨f b,hg b ⟨hb,le_rfl⟩,?_⟩
  rw [← h0]
  refine ((h1.joinedIn 0 (left_mem_Icc.mpr hb.le) b (right_mem_Icc.mpr hb.le)).map hf).mono ?_
  rintro _ ⟨t,ht,rfl⟩
  rcases ht.1.eq_or_lt with he|he
  · rw [← he,h0]; exact hu
  exact hU (hg t ⟨he,ht.2⟩)

end

end StructureCompetition.SemiGeometry
