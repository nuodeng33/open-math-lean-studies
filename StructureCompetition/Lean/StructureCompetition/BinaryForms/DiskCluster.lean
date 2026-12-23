module

public import StructureCompetition.BinaryForms.RatioPotential
public import Mathlib.Topology.ExtendFrom

/-! A finite cluster set on a connected disk cap is a singleton when the function has compact range closure. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

open Metric

variable {q : ℂ} {B : ℂ → ℂ} {K : Set ℂ}

theorem disk_cluster_subsingleton (hb : ContinuousOn B unitDisk)
    (hk : IsCompact K) (hm : MapsTo B unitDisk K)
    (hf : {z | MapClusterPt z (𝓝[unitDisk] q) B}.Finite) :
    {z | MapClusterPt z (𝓝[unitDisk] q) B}.Subsingleton := by
  rintro x (hx : MapClusterPt x _ _) y (hy : MapClusterPt y _ _)
  by_contra hne
  obtain ⟨r,⟨hr,hr'⟩,hv⟩ := (Set.Ioo_infinite (dist_pos.mpr (Ne.symm hne))).exists_notMem_finite
    (hf.image (fun z => dist z x))
  have hs := hk.inter_right (isClosed_eq (continuous_id.dist (continuous_const (y := x)))
    (continuous_const (y := r)))
  have hh : ∀ᶠ w in 𝓝[unitDisk] q, B w∉K∩{z | dist z x=r} := by
    rw [←Filter.not_frequently]
    intro hw
    obtain ⟨z,hz,hc⟩ := hs.exists_mapClusterPt_of_frequently hw
    exact hv ⟨z,hc,hz.2⟩
  obtain ⟨δ,hδ,hh'⟩ := Metric.mem_nhdsWithin_iff.mp hh
  have hu : ball q δ∩unitDisk∈𝓝[unitDisk] q :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds q hδ)) self_mem_nhdsWithin
  obtain ⟨w,hw,hw'⟩ := ((hx.frequently (p := fun z => dist z x<r)
    (ball_mem_nhds x hr)).and_eventually hu).exists
  obtain ⟨v,hv,hv'⟩ := ((hy.frequently (p := fun z => r<dist z x)
    ((continuous_id.dist (continuous_const (y := x))).continuousAt
      (lt_mem_nhds hr'))).and_eventually hu).exists
  have hc : IsPreconnected (ball q δ∩unitDisk) :=
    ((convex_ball q δ).inter (convex_ball (0:ℂ) 1)).isPreconnected
  have hd : ContinuousOn (fun z => dist (B z) x) (ball q δ∩unitDisk) :=
    continuous_dist.comp_continuousOn ((hb.mono inter_subset_right).prodMk continuousOn_const)
  obtain ⟨z,hz,hz'⟩ := hc.intermediate_value hw' hv' hd
    (show r∈Icc (dist (B w) x) (dist (B v) x) from ⟨hw.le,hv.le⟩)
  exact hh' hz ⟨hm hz.2,hz'⟩

theorem disk_cluster_limit (hq : q∈closure unitDisk)
    (hb : ContinuousOn B unitDisk) (hk : IsCompact K) (hm : MapsTo B unitDisk K)
    (hf : {z | MapClusterPt z (𝓝[unitDisk] q) B}.Finite) :
    ∃ t, Tendsto B (𝓝[unitDisk] q) (𝓝 t) := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hq
  have he : ∀ᶠ w in 𝓝[unitDisk] q, B w∈K := eventually_mem_nhdsWithin.mono (fun _ h => hm h)
  obtain ⟨t,_,ht⟩ := hk.exists_mapClusterPt_of_frequently he.frequently
  exact ⟨t,hk.tendsto_nhds_of_unique_mapClusterPt he
    (fun _ _ hx => disk_cluster_subsingleton hb hk hm hf hx ht)⟩

end
end StructureCompetition.BinaryForms
