module

public import StructureCompetition.BinaryForms.DiskCluster

/-! Finite limit fibers give a continuous extension of the normalized ratio to the closed disk. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

open Metric

variable {d : ℕ} {H : ℂ[X]} {q t : ℂ} {B : ℂ → ℂ}

theorem DiskData.finite_fiber (h : DiskData d H) (q : ℂ) :
    {t | ratioEquation d H q t=0}.Finite := by
  classical
  let R := H.comp (C q*X)-C (1+(q^d)^2)*X^d
  have hr (t) : R.eval t=ratioEquation d H q t := by
    simp only [R,eval_sub,eval_comp,eval_mul,eval_X,eval_C,eval_pow,ratioEquation]
  have hn : R≠0 := by
    intro he
    have hv := hr 0
    rw [he,eval_zero] at hv
    exact h.ratio_ne hv.symm rfl
  exact R.roots.toFinset.finite_toSet.subset (fun t ht =>
    Multiset.mem_toFinset.mpr ((mem_roots hn).mpr ((hr t).trans ht)))

theorem RatioBranch.cluster_root (h : RatioBranch d H B)
    (ht : MapClusterPt t (𝓝[unitDisk] q) B) : ratioEquation d H q t=0 := by
  obtain ⟨u,hu,hv⟩ := ht.exists_seq_tendsto
  have hg : Tendsto (fun n => (u n,B (u n))) atTop (𝓝 (q,t)) :=
    (hv.mono_right nhdsWithin_le_nhds).prodMk_nhds hu
  have hh := ((ratio_continuous d H).tendsto (q,t)).comp hg
  exact tendsto_nhds_unique hh (tendsto_const_nhds.congr'
    ((hv.eventually eventually_mem_nhdsWithin).mono (fun n hn => (h.root _ hn).symm)))

theorem RatioBranch.limit (h : RatioBranch d H B) (hq : q∈closure unitDisk) :
    ∃ t, Tendsto B (𝓝[unitDisk] q) (𝓝 t) := by
  have hk := (ratio_compact h.data.positive H).image continuous_snd
  refine disk_cluster_limit hq h.cont hk (fun w hw => ?_) ?_
  · exact ⟨(w,B w),⟨(mem_disk.mp hw).le,(mem_disk.mp (h.inside _ hw)).le,h.root _ hw⟩,rfl⟩
  exact (h.data.finite_fiber q).subset (fun _ ht => h.cluster_root ht)

theorem disk_closure : closure unitDisk=closedBall 0 1 := closure_ball _ one_ne_zero

theorem RatioBranch.extension (h : RatioBranch d H B) :
    ∃ T, RatioBranch d H T ∧ EqOn T B unitDisk ∧ ContinuousOn T (closedBall 0 1) := by
  let T := extendFrom unitDisk B
  have he : EqOn T B unitDisk := extendFrom_extends h.cont
  have hc : ContinuousOn T (closure unitDisk) :=
    continuousOn_extendFrom (Subset.refl _) (fun _ hx => h.limit hx)
  refine ⟨T,⟨h.data,hc.mono subset_closure,fun w hw => ?_,fun w hw => ?_⟩,
    he,disk_closure ▸ hc⟩
  · rw [he hw]
    exact h.root _ hw
  rw [he hw]
  exact h.inside _ hw

end
end StructureCompetition.BinaryForms
