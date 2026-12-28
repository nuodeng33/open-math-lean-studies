module

public import StructureCompetition.Symmetric.RawThinComponents
public import StructureCompetition.Symmetric.StableMenus

/-!
# Component menus in the original metric interfaces

A change of norm changes distances. It preserves the pointwise openness
locus, the robust locus, the Glaeser operator, and the stable core. The
normed presentations below recompute the components in the changed
codomain and still give precisely the menus of the old closed images,
evaluated in the new metric.
-/

@[expose] public section
open scoped Matrix Matrix.Norms.Elementwise Topology
namespace StructureCompetition.RankOneAtom
open HermMat
variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}

section Transport
variable {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]

theorem glaeserStep_post_homeomorph (e : X ≃ₜ Y) (f : P → X) (S : Set P) :
    glaeserStep (e ∘ f) S = glaeserStep f S := by
  ext p
  rw [mem_glaeserStep_iff, mem_glaeserStep_iff]
  simp only [Set.image_comp, Set.range_comp, ← e.image_closure]
  simp only [Function.comp_apply, ← e.isEmbedding.map_nhdsWithin_eq, Filter.mem_map,
    Set.preimage_image_eq _ e.injective]

theorem openLocus_post_homeomorph (e : X ≃ₜ Y) (f : P → X) :
    openLocus (e ∘ f) = openLocus f := by
  rw [← glaeserStep_univ, glaeserStep_post_homeomorph, glaeserStep_univ]

theorem robustLocus_post_homeomorph (e : X ≃ₜ Y) (f : P → X) :
    robustLocus (e ∘ f) = robustLocus f := by
  rw [robustLocus, openLocus_post_homeomorph]; rfl

theorem stableCore_post_homeomorph (e : X ≃ₜ Y) (f : P → X) :
    stableCore (e ∘ f) = stableCore f := by
  simp only [stableCore, isOpenMap_restrictToTarget_iff_subset_glaeserStep,
    glaeserStep_post_homeomorph]

theorem component_images_post_homeomorph (e : X ≃ₜ Y) (f : P → X) :
    Set.range (fun c => (e ∘ f) '' componentSet (e ∘ f) c) =
      Set.range (fun c => e '' (f '' componentSet f c)) := by
  unfold componentSet
  rw [robustLocus_post_homeomorph]
  simp only [Set.image_comp]

theorem stable_images_post_homeomorph (e : X ≃ₜ Y) (f : P → X) :
    Set.range (fun c => (e ∘ f) '' stableComponentSet (e ∘ f) c) =
      Set.range (fun c => e '' (f '' stableComponentSet f c)) := by
  unfold stableComponentSet
  rw [stableCore_post_homeomorph]
  simp only [Set.image_comp]

end Transport

section Metric
variable {ι P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X] [PseudoMetricSpace Y]

/-- Closing each member separately does not require finite or nonempty indices. -/
theorem menu_errors_closure (S : ι → Set Y) (K : Set Y) :
    W_inf S K = W_inf (fun i => closure (S i)) K ∧
      ∀ j, W S K j = W (fun i => closure (S i)) K j := by
  have he : globalClosure S = globalClosure (fun i => closure (S i)) := by
    apply Set.Subset.antisymm
    · exact closure_mono (Set.iUnion_mono fun _ => subset_closure)
    · exact closure_minimal (Set.iUnion_subset fun i =>
        closure_mono (Set.subset_iUnion S i)) isClosed_closure
  refine ⟨by rw [W_inf,W_inf,he],fun j => ?_⟩
  unfold W menuErr menuPointErr strategyErr closedAttainable
  simp only [closure_closure]

theorem robust_errors_post_homeomorph (e : X ≃ₜ Y) (f : P → X) (K : Set Y) :
    W_inf_R (e ∘ f) K = W_inf (fun c => e '' closure (f '' componentSet f c)) K ∧
      ∀ j, W_R (e ∘ f) K j = W (fun c => e '' closure (f '' componentSet f c)) K j := by
  obtain ⟨hi,h⟩ := menu_errors_of_range_eq (component_images_post_homeomorph e f) K
  obtain ⟨hi',h'⟩ := menu_errors_closure (fun c => e '' (f '' componentSet f c)) K
  simp only [e.image_closure]
  exact ⟨hi.trans hi', fun j => (h j).trans (h' j)⟩

theorem stable_errors_post_homeomorph (e : X ≃ₜ Y) (f : P → X) (K : Set Y) :
    W_inf_M (e ∘ f) K = W_inf (fun c => e '' closure (f '' stableComponentSet f c)) K ∧
      ∀ j, W_M (e ∘ f) K j = W (fun c => e '' closure (f '' stableComponentSet f c)) K j := by
  obtain ⟨hi,h⟩ := menu_errors_of_range_eq (stable_images_post_homeomorph e f) K
  obtain ⟨hi',h'⟩ := menu_errors_closure (fun c => e '' (f '' stableComponentSet f c)) K
  simp only [e.image_closure]
  exact ⟨hi.trans hi',fun j => (h j).trans (h' j)⟩

end Metric

section Norm
variable {P X : Type*} [TopologicalSpace P] [NormedAddCommGroup X]
  [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- The identity as a homeomorphism for an arbitrary real norm on a
finite-dimensional space. No equality of the two metrics is asserted. -/
noncomputable def normHomeomorph (N : RealNorm X) : X ≃ₜ WithNorm N := by
  refine ⟨WithNorm.ofX N, ?_, ?_⟩
  · obtain ⟨_,C,_,hC,h⟩ := N.equiv_ambient
    refine (LipschitzWith.of_dist_le_mul (K := ⟨C,hC.le⟩) ?_).continuous
    intro x y
    rw [WithNorm.dist_eq, dist_eq_norm]
    exact (h (x-y)).2
  · obtain ⟨c,_,hc,_,h⟩ := N.equiv_ambient
    refine (LipschitzWith.of_dist_le_mul (K := ⟨c⁻¹,(inv_pos.mpr hc).le⟩) ?_).continuous
    intro x y
    change dist (WithNorm.toX N x) (WithNorm.toX N y) ≤ c⁻¹ * dist x y
    rw [WithNorm.dist_eq, dist_eq_norm, le_inv_mul_iff₀ hc]
    exact (h _).1

theorem robust_norm_menus (N : RealNorm X) (f : P → X) :
    W_inf_R (WithNorm.ofX N ∘ f) (Metric.sphere (0 : WithNorm N) 1) =
      WithNorm.W_inf_norm N (fun c => closure (f '' componentSet f c)) ∧
    ∀ j, W_R (WithNorm.ofX N ∘ f) (Metric.sphere (0 : WithNorm N) 1) j =
      WithNorm.W_norm N (fun c => closure (f '' componentSet f c)) j :=
  robust_errors_post_homeomorph (normHomeomorph N) f _

theorem stable_norm_menus (N : RealNorm X) (f : P → X) :
    W_inf_M (WithNorm.ofX N ∘ f) (Metric.sphere (0 : WithNorm N) 1) =
      WithNorm.W_inf_norm N (fun c => closure (f '' stableComponentSet f c)) ∧
    ∀ j, W_M (WithNorm.ofX N ∘ f) (Metric.sphere (0 : WithNorm N) 1) j =
      WithNorm.W_norm N (fun c => closure (f '' stableComponentSet f c)) j :=
  stable_errors_post_homeomorph (normHomeomorph N) f _

omit [TopologicalSpace P] in
theorem adaptive_norm_target (N : RealNorm X) (f : P → X) :
    W_inf_target (WithNorm.ofX N ∘ f) (Metric.sphere (0 : WithNorm N) 1) =
      WithNorm.W_inf_norm N (fun _ : Unit => closure (Set.range f)) := by
  have he : WithNorm.ofX N '' closure (Set.range f) = closure (WithNorm.ofX N '' Set.range f) :=
    (normHomeomorph N).image_closure _
  unfold W_inf_target WithNorm.W_inf_norm W_inf globalClosure
  rw [Set.range_comp,Set.iUnion_const,he,closure_closure]

end Norm

/-- Exact image families for the two parameter spaces, before closure. -/
theorem raw_thin_exact_images (𝕜 : Type*) [RCLike 𝕜] (h2 : 2 ≤ m) (hm : m < n) :
    Set.range (fun c => rawMap '' componentSet (rawMap (𝕜 := 𝕜) (n := n) (m := m)) c) =
      Set.range (fun c => effMap 𝕜 n m '' componentSet (effMap 𝕜 n m) c) := by
  obtain ⟨e,he⟩ := raw_thin_components 𝕜 h2 hm
  exact (congrArg Set.range (funext fun c => (he c).2.2.1)).trans
    (e.surjective.range_comp (fun c => effMap 𝕜 n m '' componentSet (effMap 𝕜 n m) c))

theorem raw_thin_robust_dense (𝕜 : Type*) [RCLike 𝕜] (h2 : 2 ≤ m) (hm : m < n) :
    closure (rawMap '' robustLocus (rawMap (𝕜 := 𝕜) (n := n) (m := m))) =
      closure (Set.range (rawMap (𝕜 := 𝕜) (n := n) (m := m))) := by
  obtain ⟨g,hg⟩ := raw_thin_dense_upper_bound 𝕜 h2 hm
  apply Set.Subset.antisymm (closure_mono (Set.image_subset_range _ _))
  rw [← hg]
  exact closure_mono (Set.iUnion_subset fun _ => Set.image_mono
    (componentSet_subset_robustLocus _ _))

/-- Native robust errors for arbitrary test sets, using the actual raw
and effective components. Both adaptive errors use the full target. -/
theorem raw_thin_native_menus (h2 : 2 ≤ m) (hm : m < n) (K : Set (HermMat 𝕜 n)) :
    W_inf_R (rawMap (m := m)) K = W_inf_target (effMap 𝕜 n m) K ∧
    W_inf_R (effMap 𝕜 n m) K = W_inf_target (effMap 𝕜 n m) K ∧
    ∀ j, W_R (rawMap (m := m)) K j = W_R (effMap 𝕜 n m) K j := by
  obtain ⟨hi,h⟩ := menu_errors_of_range_eq (raw_thin_exact_images 𝕜 h2 hm) K
  have ht : W_inf_R (rawMap (m := m)) K = W_inf_target (effMap 𝕜 n m) K := by
    rw [W_inf_R_eq_target _ _ (raw_thin_robust_dense 𝕜 h2 hm)]
    exact W_inf_target_comp (effMap 𝕜 n m) collapse_surjective K
  exact ⟨ht,hi.symm.trans ht,h⟩

/-- Robust and stable adaptation both see the full closed target after
an arbitrary homeomorphic change of the output space. -/
theorem adaptive_post_homeomorph {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [PseudoMetricSpace Y] (e : X ≃ₜ Y) (f : P → X) (K : Set Y)
    (hd : closure (f '' robustLocus f) = closure (Set.range f)) :
    W_inf_R (e ∘ f) K = W_inf_target (e ∘ f) K ∧
    W_inf_M (e ∘ f) K = W_inf_target (e ∘ f) K := by
  have hr : closure ((e ∘ f) '' robustLocus (e ∘ f)) = closure (Set.range (e ∘ f)) := by
    rw [robustLocus_post_homeomorph, Set.image_comp, Set.range_comp, ← e.image_closure,
      ← e.image_closure, hd]
  refine ⟨W_inf_R_eq_target _ _ hr, W_inf_M_eq_target _ _ ?_⟩
  exact Set.Subset.antisymm (closure_mono (Set.image_subset_range _ _))
    (hr.symm.le.trans (closure_mono (Set.image_mono (robustLocus_subset_stableCore _))))

/-- Equality of arbitrary-test-set errors after changing the norm, with
the robust locus and components recomputed in the new codomain. -/
theorem raw_thin_native_norm (h2 : 2 ≤ m) (hm : m < n) (N : RealNorm (HermMat 𝕜 n))
    (K : Set (WithNorm N)) :
    W_inf_R (WithNorm.ofX N ∘ rawMap (m := m)) K =
      W_inf_target (WithNorm.ofX N ∘ effMap 𝕜 n m) K ∧
    W_inf_R (WithNorm.ofX N ∘ effMap 𝕜 n m) K =
      W_inf_target (WithNorm.ofX N ∘ effMap 𝕜 n m) K ∧
    ∀ j, W_R (WithNorm.ofX N ∘ rawMap (m := m)) K j =
      W_R (WithNorm.ofX N ∘ effMap 𝕜 n m) K j := by
  let e := normHomeomorph N
  have he : Set.range (fun c => (e ∘ rawMap (m := m)) '' componentSet (e ∘ rawMap (m := m)) c) =
      Set.range (fun c => (e ∘ effMap 𝕜 n m) '' componentSet (e ∘ effMap 𝕜 n m) c) := by
    rw [component_images_post_homeomorph,component_images_post_homeomorph]
    have h := congrArg (Set.image (Set.image e)) (raw_thin_exact_images 𝕜 h2 hm)
    rw [← Set.range_comp, ← Set.range_comp] at h
    exact h
  obtain ⟨hi,h⟩ := menu_errors_of_range_eq he K
  have ht : W_inf_R (WithNorm.ofX N ∘ rawMap (m := m)) K =
      W_inf_target (WithNorm.ofX N ∘ effMap 𝕜 n m) K :=
    (adaptive_post_homeomorph e rawMap K (raw_thin_robust_dense 𝕜 h2 hm)).1.trans
      (W_inf_target_comp (WithNorm.ofX N ∘ effMap 𝕜 n m) collapse_surjective K)
  exact ⟨ht,hi.symm.trans ht,h⟩

/-- An arbitrary norm on the output space, evaluated directly by the
stable-core menu interface for every positive menu capacity. -/
theorem stable_native_norm (hn : 2 ≤ n) (N : RealNorm (HermMat 𝕜 n)) (j : ℕ) (hj : 1 ≤ j) :
    W_M (WithNorm.ofX N ∘ effMap 𝕜 n m) (Metric.sphere (0 : WithNorm N) 1) j =
      W_inf_target (WithNorm.ofX N ∘ effMap 𝕜 n m) (Metric.sphere (0 : WithNorm N) 1) := by
  rw [(stable_norm_menus N _).2 j,adaptive_norm_target]
  exact (stable_menu_any_norm (m := m) hn N j hj).trans
    (congrArg (fun S => WithNorm.W_inf_norm N (fun _ : Unit => S))
      (closure_range_effMap m).symm)

/-- A single full raw component implies a zero native error even if
other raw components have smaller closed outputs. -/
theorem raw_native_full (N : RealNorm (HermMat 𝕜 n))
    (h : ∃ c, rawOutputs 𝕜 n m c = Set.univ) :
    W_inf_R (WithNorm.ofX N ∘ rawMap (m := m)) (Metric.sphere (0 : WithNorm N) 1) = 0 ∧
    ∀ j ≥ 1, W_R (WithNorm.ofX N ∘ rawMap (m := m)) (Metric.sphere (0 : WithNorm N) 1) j = 0 := by
  obtain ⟨hi,hj⟩ := robust_norm_menus N (rawMap (m := m))
  obtain ⟨ha,hb⟩ := raw_errors_of_full_output N h
  exact ⟨hi.trans ha,fun j hj' => (hj j).trans (hb j hj')⟩

end StructureCompetition.RankOneAtom
