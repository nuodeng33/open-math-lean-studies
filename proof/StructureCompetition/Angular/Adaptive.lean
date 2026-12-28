module

public import StructureCompetition.Angular.AngularCore

/-! Both robust and stable outputs are dense, and one menu entry suffices away from the threshold. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {d : ℕ} {f : ℂ → ℂ} {φ : ℝ → ℝ} {ν : ℤ} {t s : ℝ}

variable {K : Set ℂ}

theorem MapData.dense_robust (h : MapData d f φ ν) : Dense (robustLocus f) := by
  intro z
  let r := fun t => ‖z‖+(t-z.arg)^2
  let u := fun t => r t • ray t
  have hc : Continuous u := (show Continuous r by unfold r;fun_prop).smul ray_continuous
  have he : u z.arg=z := by simp only [u,r,sub_self,zero_pow (by decide : 2≠0),add_zero,ray_arg]
  have ht := hc.continuousWithinAt (x := z.arg) (s := {z.arg}ᶜ)
  rw [ContinuousWithinAt,he] at ht
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,eventually_codiscrete_iff_forall_eventually_nhdsNE.mp
    h.deriv_isolated z.arg] with t hn hv
  have hp : 0<r t := add_pos_of_nonneg_of_pos (norm_nonneg _) (sq_pos_of_ne_zero
    (sub_ne_zero.mpr (show t≠z.arg from hn)))
  have hh := (crossing_iff h.continuous).mpr (fun he => hv he.deriv_eq_zero)
  exact h.regular_open (ray_scale_ne hp t) (h.lift_open (ray_scale_ne hp t)
    (positive_directed hp t) hh)

theorem MapData.dense_image (h : MapData d f φ ν) {A : Set ℂ} (ha : Dense A) :
    closure (f '' A)=closure (range f) := by
  refine Set.Subset.antisymm (closure_mono (image_subset_range _ _))
    (closure_minimal ?_ isClosed_closure)
  rintro _ ⟨p,rfl⟩
  exact (mapsTo_image f A).closure h.form.continuous (ha p)

theorem onto_target {P F : Type*} [PseudoMetricSpace F] {g : P → F} (hs : Function.Surjective g)
    {S : Set F} (hn : S.Nonempty) : W_inf_target g S=0 := by
  have hh : (fun x => Metric.infDist x (closure (range g)))=fun _ => (0:ℝ) :=
    funext fun x => Metric.infDist_zero_of_mem (subset_closure (hs x))
  rw [W_inf_target,hh,hn.image_const,csSup_singleton]

theorem MapData.adaptive (h : MapData d f φ ν) (hn : K.Nonempty) :
    W_inf_R f K=0 ∧ W_inf_M f K=0 := by
  have hv := Dense.mono (robustLocus_subset_stableCore _) h.dense_robust
  rw [W_inf_R_eq_target f K (h.dense_image h.dense_robust),
    W_inf_M_eq_target f K (h.dense_image hv),onto_target h.onto hn]
  exact ⟨rfl,rfl⟩

theorem MapData.outside_threshold (h : MapData d f φ ν) (he : ¬AtThreshold φ ν)
    (hk : IsCompact K) (hn : K.Nonempty) {j : ℕ} (hj : 1≤j) : W_M f K j=0 :=
  ((h.form.homogeneous h.degree).vertex_menu (h.vertex_criterion.mpr he) hk hn hj).trans
    (onto_target h.onto hn)

theorem degree_six_necessary (hf : Planar d f) (hd : 0<d) (hp : IsProperMap f)
    (hs : Function.Surjective f) (hk : IsCompact K) (hn : K.Nonempty) (he : 0<W_M f K 1) :
    6≤d ∧ Even d := by
  obtain ⟨φ,ν,h⟩ := hf.map_data hd hp hs
  have ht : AtThreshold φ ν := by_contra fun h' =>
    he.ne' (h.outside_threshold h' hk hn le_rfl)
  obtain ⟨rfl,_⟩ := ht
  exact h.six_le hf hd hs

end
end StructureCompetition.Angular
