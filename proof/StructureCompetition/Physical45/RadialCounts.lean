module

public import StructureCompetition.Physical45.RadialUniform

/-! The fixed boxes follow from one coincident fiber, its 39-row inverse tests and one cubic direction. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Set Filter Topology Transition45
noncomputable section

/-- All eleven targets can be selected on a single straight ray, arbitrarily close
to its initial point. The outer count is exactly ten, including for the empty inner box. -/
theorem ten_to_eleven {w d : Cubic} {x v : Fin 10 → Normal}
    (hc : Centre w x) (hm : Motion x d v) (y : Center) :
    ∃ b η L : ℝ, 0 < b ∧ 0 < η ∧ η < L ∧ ∀ ρ > (0 : ℝ),
      ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ t : Fin 11 → ℝ, (∀ m, 0 < t m ∧ t m < ρ) ∧
        Counts y a b η L (fun m => w + t m • d) := by
  obtain ⟨η,L,hη,hL,sl⟩ := shared_slack hc.positive
  obtain ⟨s,br⟩ := branches hc hm
  obtain ⟨b,hb,h⟩ := simultaneous y hc (fun i => (br i).1) sl hη
  refine ⟨b,η,L,hb,hη,hL,fun ρ hρ => ?_⟩
  have hp : ∀ i, (s i 0).1 = centralShape := fun i => by rw [(br i).1.start,hc.pure]
  have ok := ((eventually_lt_nhds hρ).and h).filter_mono
    (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have many := cuts_on_ray hp (fun i => (br i).2) hm.ordered hm.positive ok
  filter_upwards [many,self_mem_nhdsWithin,(eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds]
    with a ha (pos : 0 < a) lt
  choose t ht good ord cut using ha
  exact ⟨t,fun m => ⟨ht m,(good m).1⟩,
    all_counts (z := fun m i => s i (t m)) pos lt hη hL
      (fun _ => shifted_top hc.top hm.last _) (fun m => (good m).2.2 (ord m))
      (fun m => (good m).2.1) cut⟩

end
end StructureCompetition.Physical45.Radial
