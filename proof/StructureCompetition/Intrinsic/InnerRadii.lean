module

public import StructureCompetition.Intrinsic.ShellStep
public import StructureCompetition.Intrinsic.Radii

/-! Positive distances select a shell, and zero distances give lifts directly from compactness. -/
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

open PowerEstimate
variable [Fintype ι] {J : Finset ι} {x : E} {k B n : ℕ} {R ρ : ℝ} {U : Set E}

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
lemma center_inside (hx : active c x = J) (hk : 0 < k)
    (hs : ∀ v, gap v x ≤ R → v ∈ U) :
    centerSet c f J x R ⊆ f '' (U ∩ c.testSet k x) := by
  apply image_mono
  rintro v ⟨⟨hv,hh⟩,hd⟩
  refine ⟨hs v hv,hd,fun i hi => ?_⟩
  have mem : i ∈ J := hx ▸ active_mem.mpr hi
  rw [(hh i mem).2,zero_pow hk.ne']
  exact c.nr i v

lemma Data.fills (D : Data c f L) (hx : x ∈ c.domain) (he : active c x = J)
    (hk : 0 < k) (hf : far c J x ρ) (hu : ∀ v, gap v x ≤ ρ → v ∈ U)
    (r : Chain (n+1)) (hr : ∀ i, r i ∈ Ioc 0 ρ)
    (hg : ∃ δ > (0:ℝ), ∀ y : Y, infDist y (centerSet c f J x (r 0)) < δ →
      (∀ i, 0 < infDist y (centerSet c f J x (r i))) →
        ∃ i : Fin n, infDist y (centerSet c f J x (r i.castSucc))^B <
          infDist y (centerSet c f J x (r i.succ)))
    (hs : ∀ i : Fin n, ∀ᶠ t in 𝓝[>] (0:ℝ),
      shell c f L J x (r i.castSucc) (r i.succ) B t ⊆ f '' (U ∩ c.testSet k x)) :
    f '' (U ∩ c.testSet k x) ∈ 𝓝[L] (f x) := by
  have all := eventually_all.mpr hs
  obtain ⟨ε,hε,small⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp all
  obtain ⟨δ,hδ,step⟩ := hg
  have mem (i : Fin (n+1)) : f x ∈ centerSet c f J x (r i) :=
    center_self hx he (hr i).1.le
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (f x) (lt_min hε hδ))] with y hy hb
  have dist_le (i : Fin (n+1)) := infDist_le_dist_of_mem (x := y) (mem i)
  have hnear : dist y (f x) < ε ∧ dist y (f x) < δ := lt_min_iff.mp hb
  by_cases h : ∀ i, 0 < infDist y (centerSet c f J x (r i))
  · obtain ⟨i,hi⟩ := step y ((dist_le 0).trans_lt hnear.2) h
    have ht := (dist_le i.succ).trans_lt hnear.1
    exact small (show infDist y (centerSet c f J x (r i.succ)) ∈ Ioo 0 ε from
      ⟨h i.succ,ht⟩) i ⟨hy,rfl,hi.le⟩
  push Not at h
  obtain ⟨i,hi⟩ := h
  have hc := (D.compact_center hf (hr i).2).isClosed
  have hin := (hc.mem_iff_infDist_zero ⟨f x,mem i⟩).mpr (le_antisymm hi infDist_nonneg)
  exact center_inside he hk (fun v hv => hu v (hv.trans (hr i).2)) hin

end Lift

end
end StructureCompetition.Intrinsic
