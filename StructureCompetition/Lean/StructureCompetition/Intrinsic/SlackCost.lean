module

public import StructureCompetition.Intrinsic.ActiveIndices
public import StructureCompetition.Intrinsic.TubeLifts

/-! A common local positive coefficient handles constraints inactive at a nearby lift. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Lift
open RealProjection SemiGeometry Metric Module
open scoped Classical
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {ι : Type} {c : HeightRule E ι} {f : E → Y} {L : Set Y}

variable {J : Finset ι} {x v : E} {t R : ℝ} {N k : ℕ}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma slack_cost (c : HeightRule E ι) (J : Finset ι) (v : E) :
    ∃ d ∈ Ioc (0:ℝ) 1, ∀ᶠ w in 𝓝 v, ∀ i ∈ J, c.r i v ≠ 0 → d < c.r i w := by
  have h : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ i ∈ J, c.r i v ≠ 0 → d < c.r i v := by
    rw [Finset.eventually_all]
    intro i _
    by_cases hr : c.r i v = 0
    · exact Eventually.of_forall fun _ hf => False.elim (hf hr)
    have hp := lt_of_le_of_ne (c.nr i v) (Ne.symm hr)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)] with a ha _
    exact ha
  obtain ⟨d,hd,le⟩ := (h.and (show ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ Ioc 0 1 from
    Ioc_mem_nhdsGT zero_lt_one)).exists
  refine ⟨d,le,?_⟩
  rw [Finset.eventually_all]
  intro i hi
  by_cases hr : c.r i v = 0
  · exact Eventually.of_forall fun _ hf => False.elim (hf hr)
  exact ((c.cr i).continuousAt.eventually (lt_mem_nhds (hd i hi hr))).mono fun _ ha _ => ha

omit [NormedSpace ℝ Y] in
lemma pointLift.buffer (hv : pointLift c f L k v) (le : gap v x < R)
    (hb : ∀ i ∈ J, c.h i v ^ N < t) :
    ∃ d > (0:ℝ), ∀ᶠ z in 𝓝[L] (f v), ∀ a ∈ Ioc 0 d,
      z ∈ f '' (Lift.buffer c J x R N k t a ∩ c.domain) := by
  obtain ⟨d,hd,hs⟩ := slack_cost c J v
  have hh : ∀ᶠ w in 𝓝 v, ∀ i ∈ J, c.h i w^N < t := by
    rw [Finset.eventually_all]
    exact fun i hi => ((c.ch i).pow N).continuousAt.eventually (gt_mem_nhds (hb i hi))
  have hl : ∀ᶠ w in 𝓝 v, gap w x < R :=
    (gap_cont x).continuousAt.eventually (gt_mem_nhds le)
  refine ⟨d,hd.1,?_⟩
  filter_upwards [hv _ (hl.and (hh.and hs))] with z hz a ha
  obtain ⟨w,⟨⟨hw,h1,h2⟩,hw'⟩,eq⟩ := hz
  refine ⟨w,⟨⟨hw,fun i hi => ⟨h1 i hi,?_⟩⟩,hw'.1⟩,eq⟩
  by_cases hr : c.r i v = 0
  · exact (mul_le_of_le_one_left (pow_nonneg (c.nh i w) k) (ha.2.trans hd.2)).trans
      (hw'.2 i hr)
  exact (mul_le_of_le_one_right ha.1.le (pow_le_one₀ (c.nh i w) (c.cap i w))).trans
    (ha.2.trans (h2 i hi hr).le)

end Lift

end
end StructureCompetition.Intrinsic
