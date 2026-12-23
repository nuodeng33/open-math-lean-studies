module

public import StructureCompetition.Angular.UniformLifts

/-! A cone admits an open restriction through its vertex exactly when its stable image covers the closed target. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {P F : Type*} [TopologicalSpace P]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {d : ℕ} {C : Cone P} {f : P → F} {x : P} {y : F} {t : ℝ}

theorem Homogeneous.small_lift (h : Homogeneous C d f) {a M : ℝ}
    (ha : 0<a) (hm : 0<M) (hy : y∈closure (range f))
    (hh : ‖y‖<(a/M)^d) (hn : y≠0)
    (hs : ∀ z∈closure (range f), ‖z‖=1 → ∃ p∈stableCore f, f p=z ∧ C.size p<M) :
    ∃ x∈stableCore f, f x=y ∧ C.size x<a := by
  have hp := norm_pos_iff.mpr hn
  have he := h.closure_scale (inv_pos.mpr hp).le hy
  obtain ⟨x,hx,hf,hm'⟩ := hs _ he (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne'])
  let r := ‖y‖^((d:ℝ)⁻¹)
  have hr : 0<r := by unfold r;positivity
  have hv : r^d=‖y‖ := Real.rpow_inv_natCast_pow hp.le h.degree.ne'
  have ht : r<a/M := lt_of_pow_lt_pow_left₀ d (by positivity) (hv.trans_lt hh)
  refine ⟨_,h.stable_scale hr hx,?_,?_⟩
  · rw [h.scale _ hr.le,hv,hf,smul_inv_smul₀ hp.ne']
  rw [C.size_scale _ hr.le]
  exact (mul_lt_mul_of_pos_left hm' hr).trans ((lt_div_iff₀ hm).mp ht)

theorem Homogeneous.of_nonzero [ProperSpace F] (h : Homogeneous C d f)
    (hs : ∀ y∈closure (range f), y≠0 → y∈f '' stableCore f) : C.vertex∈stableCore f := by
  obtain ⟨M,hm,hl⟩ := short_lifts C hs
  refine in_stable (X := insert C.vertex (stableCore f)) ?_ (mem_insert _ _)
  rintro p (rfl|hp) U hu
  · obtain ⟨a,ha,hU⟩ := C.small U hu
    rw [h.vertex,Metric.mem_nhdsWithin_iff]
    refine ⟨(a/M)^d,by positivity,?_⟩
    rintro z ⟨hz,hz'⟩
    by_cases hn : z=0
    · exact ⟨C.vertex,⟨mem_of_mem_nhds hu,mem_insert _ _⟩,h.vertex.trans hn.symm⟩
    rw [Metric.mem_ball,dist_zero_right] at hz
    obtain ⟨q,hq,hq',hb⟩ := h.small_lift ha hm hz' hz hn hl
    exact ⟨q,⟨hU _ hb,mem_insert_of_mem _ hq⟩,hq'⟩
  exact Filter.mem_of_superset (stable_open hp hu)
    (image_mono (inter_subset_inter_right _ (subset_insert _ _)))

theorem Homogeneous.vertex_iff [ProperSpace F] (h : Homogeneous C d f) :
    C.vertex∈stableCore f ↔ f '' stableCore f=closure (range f) :=
  ⟨h.covers,fun he => h.of_nonzero (fun _ hz _ => he.symm ▸ hz)⟩

end
end StructureCompetition.Angular
