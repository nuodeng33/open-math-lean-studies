module

public import StructureCompetition.Intrinsic.LiftFrame
public import Mathlib.Topology.MetricSpace.Thickening

/-! A uniform tube for the inner center and a common positive cost on a compact outer level. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

open RealProjection SemiGeometry Metric
variable {Y : Type} [MetricSpace Y] {L K A : Set Y}

lemma image_tube (hc : IsCompact K) (hn : K.Nonempty)
    (ha : ∀ y ∈ K, A ∈ 𝓝[L] y) {B : ℕ} :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ L, infDist y K ^ B ≤ t → y ∈ A := by
  have hg : {y | y ∈ L → y ∈ A} ∈ 𝓝ˢ K :=
    mem_nhdsSet_iff_forall.mpr fun y hy =>
      eventually_nhdsWithin_iff.mp (show ∀ᶠ z in 𝓝[L] y, z ∈ A from ha _ hy)
  obtain ⟨ε,hε,h⟩ := (Metric.mem_nhdsSet_iff hc).mp hg
  filter_upwards [Ioo_mem_nhdsGT (pow_pos hε B)] with t ht y hy he
  exact h ((mem_thickening_iff_infDist_lt hn).mpr
    (lt_of_pow_lt_pow_left₀ B hε.le (he.trans_lt ht.2))) hy

lemma compact_level [ProperSpace Y] (hc : IsCompact K) (hn : K.Nonempty)
    (hL : IsClosed L) (t : ℝ) (B : ℕ) (A : Set Y) :
    IsCompact {y ∈ L | t = infDist y K ∧ infDist y A ^ B ≤ t} := by
  have hs : IsClosed {y ∈ L | t = infDist y K ∧ infDist y A ^ B ≤ t} :=
    hL.inter ((isClosed_eq continuous_const (continuous_infDist_pt K)).inter
      (isClosed_le ((continuous_infDist_pt A).pow B) continuous_const))
  apply (hc.cthickening (r := t+1)).of_isClosed_subset hs
  intro y hy
  exact (thickening_subset_interior_cthickening _ _ |>.trans interior_subset)
    ((mem_thickening_iff_infDist_lt hn).mpr (hy.2.1.symm.trans_lt (lt_add_one _)))

lemma common_cost (hc : IsCompact K) (hs : K ⊆ L) {P : Y → ℝ → Prop}
    (h : ∀ y ∈ K, ∃ a > (0:ℝ), ∀ᶠ z in 𝓝[L] y, ∀ u ∈ Ioc 0 a, P z u) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ y ∈ K, P y a := by
  have all : {v : Y × ℝ | v.1 ∈ L → P v.1 v.2} ∈ 𝓝ˢ K ×ˢ 𝓝[>] (0:ℝ) := by
    apply hc.mem_nhdsSet_prod_of_forall
    intro y hy
    obtain ⟨a,ha,hh⟩ := h y hy
    exact mem_of_superset (prod_mem_prod (eventually_nhdsWithin_iff.mp hh)
      (Ioc_mem_nhdsGT ha)) (fun _ hv hl => hv.1 hl _ hv.2)
  obtain ⟨U,hU,V,hV,sub⟩ := Filter.mem_prod_iff.mp all
  filter_upwards [hV] with a ha y hy
  exact sub (show (y,a) ∈ U ×ˢ V from ⟨subset_of_mem_nhdsSet hU hy,ha⟩) (hs hy)

end
end StructureCompetition.Intrinsic
