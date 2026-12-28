module

public import StructureCompetition.Angular.Cones

/-! The largest open restriction is preserved by every positive radial scaling. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

section
variable {P F : Type*} [TopologicalSpace P] [TopologicalSpace F] {f : P → F} {x : P}

theorem stable_open {U : Set P} (hx : x∈stableCore f) (hu : U∈𝓝 x) :
    f '' (U∩stableCore f)∈𝓝[closure (range f)] (f x) :=
  ((mem_glaeserStep_iff f _ x).mp (by rw [glaeserStep_stableCore];exact hx)).2 _ hu

theorem in_stable {X : Set P}
    (h : ∀ x∈X, ∀ U∈𝓝 x, f '' (U∩X)∈𝓝[closure (range f)] (f x)) : X⊆stableCore f :=
  subset_stableCore_of_isOpenMap f
    ((isOpenMap_restrictToTarget_iff_subset_glaeserStep f X).mpr
      (fun x hx => (mem_glaeserStep_iff f X x).mpr ⟨hx,h x hx⟩))

end
variable {P F : Type*} [TopologicalSpace P]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {d : ℕ} {C : Cone P} {f : P → F} {x : P} {y : F} {t : ℝ}

theorem Homogeneous.range_scale (h : Homogeneous C d f) (ht : 0≤t) :
    MapsTo (fun y => t • y) (range f) (range f) := by
  rintro _ ⟨p,rfl⟩
  refine ⟨C.radius (t^((d:ℝ)⁻¹)) p,?_⟩
  rw [h.scale _ (by positivity),Real.rpow_inv_natCast_pow ht h.degree.ne']

theorem Homogeneous.closure_scale (h : Homogeneous C d f) (ht : 0≤t) :
    MapsTo (fun y => t • y) (closure (range f)) (closure (range f)) :=
  (h.range_scale ht).closure (continuous_const.smul continuous_id)

theorem Homogeneous.stable_scale (h : Homogeneous C d f) (ht : 0<t) (hx : x∈stableCore f) :
    C.radius t x∈stableCore f := by
  refine in_stable (X := C.radius t '' stableCore f) ?_ (mem_image_of_mem _ hx)
  rintro _ ⟨p,hp,rfl⟩ U hu
  have hv := stable_open hp ((C.radius_continuous t).continuousAt hu)
  have he : Tendsto (fun y : F => (t^d)⁻¹ • y)
      (𝓝[closure (range f)] (f (C.radius t p))) (𝓝[closure (range f)] (f p)) := by
    rw [h.scale _ ht.le]
    have hc : Continuous (fun y : F => (t^d)⁻¹ • y) := by fun_prop
    simpa only [inv_smul_smul₀ (show t^d≠0 by positivity)] using
      (hc.continuousWithinAt (x := t^d • f p)).tendsto_nhdsWithin
        (h.closure_scale (by positivity))
  apply Filter.mem_of_superset (Filter.mem_map.mp (he hv))
  rintro z ⟨q,⟨hq,hq'⟩,eq⟩
  exact ⟨C.radius t q,⟨hq,mem_image_of_mem _ hq'⟩,by
    rw [h.scale _ ht.le,eq,smul_inv_smul₀ (by positivity)]⟩

theorem Homogeneous.output_scale (h : Homogeneous C d f) (ht : 0<t)
    (hy : y∈f '' stableCore f) : t • y∈f '' stableCore f := by
  obtain ⟨x,hx,rfl⟩ := hy
  refine ⟨_,h.stable_scale (show 0<t^((d:ℝ)⁻¹) by positivity) hx,?_⟩
  rw [h.scale _ (by positivity),Real.rpow_inv_natCast_pow ht.le h.degree.ne']

end
end StructureCompetition.Angular
