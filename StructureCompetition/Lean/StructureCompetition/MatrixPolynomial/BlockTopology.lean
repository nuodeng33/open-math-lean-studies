module

public import StructureCompetition.MatrixPolynomial.Main

@[expose] public section

open scoped Topology Matrix.Norms.L2Operator
open Filter

namespace StructureCompetition.MatrixPolynomial

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, TopologicalSpace (X i)]

/-! Finite independent blocks, MATRIX-POLYNOMIAL §5. All components
are taken in the actual product domain with its product topology. -/

variable (f : ∀ i, X i → X i)
variable (hs : ∀ i, Function.Surjective (f i))

omit [Fintype ι] in
include hs in
theorem pi_openLocus :
    openLocus (Pi.map f) = Set.univ.pi (fun i => openLocus (f i)) := by
  have hall := Set.range_eq_univ.mpr (Function.Surjective.piMap hs)
  ext x
  rw [Set.mem_univ_pi]
  constructor
  · intro hx i U hu
    have hV := hx _ ((continuous_apply i).continuousAt.preimage_mem_nhds (x := x) hu)
    rw [hall, closure_univ, nhdsWithin_univ] at hV
    rw [Set.range_eq_univ.mpr (hs i), closure_univ, nhdsWithin_univ]
    apply mem_of_superset ((isOpenMap_eval i).image_mem_nhds hV)
    rintro _ ⟨_, ⟨y,hy,rfl⟩,rfl⟩
    exact ⟨y i,hy,rfl⟩
  · intro hx U hu
    rw [hall, closure_univ, nhdsWithin_univ, nhds_pi]
    rw [nhds_pi, Filter.mem_pi] at hu
    obtain ⟨I,hI,V,hv,hsub⟩ := hu
    apply mem_of_superset _ (Set.image_mono hsub)
    rw [Set.piMap_image_pi (fun i _ => hs i)]
    apply Filter.pi_mem_pi hI
    intro i _
    have he := hx i _ (hv i)
    rwa [Set.range_eq_univ.mpr (hs i), closure_univ, nhdsWithin_univ] at he

include hs in
theorem pi_robustLocus :
    robustLocus (Pi.map f) = Set.univ.pi (fun i => robustLocus (f i)) := by
  rw [robustLocus, pi_openLocus f hs]
  apply Set.Subset.antisymm
  · intro x hx
    apply Set.mem_univ_pi.mpr
    intro i
    have hv := (isOpenMap_eval (X := X) i).image_mem_nhds (mem_interior_iff_mem_nhds.mp hx)
    apply mem_interior_iff_mem_nhds.mpr
    exact mem_of_superset hv (by rintro _ ⟨y,hy,rfl⟩; exact hy i trivial)
  · refine interior_maximal ?_ (isOpen_set_pi Set.finite_univ (fun i _ => isOpen_robustLocus _))
    exact fun _ h i hi => robustLocus_subset_openLocus _ (h i hi)

omit [Fintype ι] in
lemma component_eq_of_common {Y : Type*} [TopologicalSpace Y] {g : Y → Y}
    {c d : ConnectedComponents (robustLocus g)} {y : Y}
    (hc : y ∈ componentSet g c) (hd : y ∈ componentSet g d) : c = d := by
  obtain ⟨h,he⟩ := hc
  exact he.symm.trans hd.choose_spec

include hs in
lemma pi_component_projection (c : ConnectedComponents (robustLocus (Pi.map f))) (i : ι) :
    ∃ d, Function.eval i '' componentSet (Pi.map f) c ⊆ componentSet (f i) d := by
  refine connected_subset_robustLocus_subset_component (f i)
    ((isConnected_componentSet _ c).image _ (continuous_apply i).continuousOn) ?_
  rintro _ ⟨x,hx,rfl⟩
  have h := componentSet_subset_robustLocus _ c hx
  rw [pi_robustLocus f hs,Set.mem_univ_pi] at h
  exact h i

include hs in
theorem pi_component_set (a : ∀ i, ConnectedComponents (robustLocus (f i))) :
    ∃ c, componentSet (Pi.map f) c = Set.univ.pi fun i => componentSet (f i) (a i) := by
  let S := Set.univ.pi fun i => componentSet (f i) (a i)
  have hc : IsConnected S := isConnected_univ_pi.mpr fun i => isConnected_componentSet _ _
  have hr : S ⊆ robustLocus (Pi.map f) := by
    rw [pi_robustLocus f hs]
    exact fun x hx i hi => componentSet_subset_robustLocus _ _ (hx i hi)
  obtain ⟨c,hcS⟩ := connected_subset_robustLocus_subset_component _ hc hr
  refine ⟨c,Set.Subset.antisymm ?_ hcS⟩
  intro x hx i hi
  obtain ⟨d,hd⟩ := pi_component_projection f hs c i
  obtain ⟨y,hy⟩ := hc.nonempty
  have he : a i = d := component_eq_of_common (hy i hi) (hd ⟨y,hcS hy,rfl⟩)
  change x i ∈ componentSet (f i) (a i)
  rw [he]
  exact hd ⟨x,hx,rfl⟩

include hs in
theorem pi_component_equiv :
    ∃ e : (∀ i, ConnectedComponents (robustLocus (f i))) ≃
        ConnectedComponents (robustLocus (Pi.map f)),
      ∀ a, componentSet (Pi.map f) (e a) = Set.univ.pi fun i => componentSet (f i) (a i) := by
  choose g hg using pi_component_set f hs
  have hi : Function.Injective g := by
    intro a b he
    obtain ⟨x,hx⟩ := componentSet_nonempty _ (g a)
    have hy : x ∈ componentSet (Pi.map f) (g b) := he ▸ hx
    rw [hg] at hx hy
    exact funext fun i => component_eq_of_common (hx i trivial) (hy i trivial)
  have ho : Function.Surjective g := by
    intro c
    choose a ha using pi_component_projection f hs c
    obtain ⟨x,hx⟩ := componentSet_nonempty _ c
    refine ⟨a,component_eq_of_common ?_ hx⟩
    rw [hg]
    exact fun i _ => ha i ⟨x,hx,rfl⟩
  exact ⟨Equiv.ofBijective g ⟨hi,ho⟩,hg⟩

include hs in
theorem pi_image_equiv :
    ∃ e : (∀ i, ConnectedComponents (robustLocus (f i))) ≃
        ConnectedComponents (robustLocus (Pi.map f)),
      ∀ a, Pi.map f '' componentSet (Pi.map f) (e a) =
        Set.univ.pi fun i => f i '' componentSet (f i) (a i) := by
  obtain ⟨e,he⟩ := pi_component_equiv f hs
  refine ⟨e,fun a => ?_⟩
  rw [he, Set.piMap_image_univ_pi]

include hs in
theorem pi_stable_eq (he : ∀ i, robustLocus (f i) = openLocus (f i)) :
    stableCore (Pi.map f) = robustLocus (Pi.map f) := by
  refine Set.Subset.antisymm ((stableCore_subset_openLocus _).trans ?_)
    (robustLocus_subset_stableCore _)
  rw [pi_robustLocus f hs, pi_openLocus f hs]
  simp only [he, Set.Subset.rfl]

/-- The actual independent block map. The product metric used below
is the maximum of the individual operator metrics. -/
noncomputable def blockMap (𝕜 : Type*) [RCLike 𝕜] (d : ι → ℕ) (P : ι → OddPosLeadPoly) :
    (∀ i, HermitianMat 𝕜 (d i)) → ∀ i, HermitianMat 𝕜 (d i) :=
  Pi.map fun i => matPoly (P i)

abbrev BlockLabels (𝕜 : Type*) [RCLike 𝕜] (d : ι → ℕ) (P : ι → OddPosLeadPoly) :=
  ∀ i, ConnectedComponents (robustLocus (matPoly (𝕜 := 𝕜) (n := d i) (P i)))

noncomputable def blockOutputs (𝕜 : Type*) [RCLike 𝕜] (d : ι → ℕ) (P : ι → OddPosLeadPoly)
    (c : ConnectedComponents (robustLocus (blockMap 𝕜 d P))) :=
  blockMap 𝕜 d P '' componentSet (blockMap 𝕜 d P) c

variable (𝕜 : Type*) [RCLike 𝕜] (d : ι → ℕ) (P : ι → OddPosLeadPoly)

omit [Fintype ι] in
theorem blockMap_surjective : Function.Surjective (blockMap 𝕜 d P) :=
  Function.Surjective.piMap fun i => surjective_matPoly (P i)

omit [Fintype ι] in
theorem blockMap_continuous : Continuous (blockMap 𝕜 d P) :=
  continuous_pi fun i => (continuous_matPoly (P i)).comp (continuous_apply i)

theorem blockMap_loci :
    stableCore (blockMap 𝕜 d P) = robustLocus (blockMap 𝕜 d P) ∧
    robustLocus (blockMap 𝕜 d P) = openLocus (blockMap 𝕜 d P) ∧
    robustLocus (blockMap 𝕜 d P) = Set.univ.pi
      (fun i => robustLocus (matPoly (𝕜 := 𝕜) (n := d i) (P i))) := by
  let F := fun i => matPoly (𝕜 := 𝕜) (n := d i) (P i)
  have hsurj : ∀ i, Function.Surjective (F i) := fun i => surjective_matPoly (P i)
  have he : ∀ i, robustLocus (F i) = openLocus (F i) := fun i =>
    robustLocus_eq_openLocus_matPoly (P i)
  refine ⟨pi_stable_eq F hsurj he, ?_, pi_robustLocus F hsurj⟩
  change robustLocus (Pi.map F) = openLocus (Pi.map F)
  rw [pi_robustLocus F hsurj, pi_openLocus F hsurj]
  simp only [he]

theorem block_component_classification :
    ∃ e : BlockLabels 𝕜 d P ≃ ConnectedComponents (robustLocus (blockMap 𝕜 d P)),
      ∀ a, componentSet (blockMap 𝕜 d P) (e a) =
        Set.univ.pi (fun i => componentSet (matPoly (P i)) (a i)) ∧
      blockOutputs 𝕜 d P (e a) = Set.univ.pi (fun i => compOutputs (P i) (a i)) ∧
      closedAttainable (blockOutputs 𝕜 d P) (e a) =
        Set.univ.pi (fun i => closedAttainable (compOutputs (P i)) (a i)) := by
  let F := fun i => matPoly (𝕜 := 𝕜) (n := d i) (P i)
  obtain ⟨e,he⟩ := pi_component_equiv F fun i => surjective_matPoly (P i)
  refine ⟨e,fun a => ⟨he a, ?_⟩⟩
  have him : blockOutputs 𝕜 d P (e a) = Set.univ.pi (fun i => compOutputs (P i) (a i)) := by
    change Pi.map F '' componentSet (Pi.map F) (e a) = _
    rw [he, Set.piMap_image_univ_pi]; rfl
  exact ⟨him, (congrArg closure him).trans (closure_pi_set _ _)⟩

theorem block_components_finite :
    Finite (ConnectedComponents (robustLocus (blockMap 𝕜 d P))) ∧
    Nonempty (ConnectedComponents (robustLocus (blockMap 𝕜 d P))) := by
  obtain ⟨e,-⟩ := block_component_classification 𝕜 d P
  exact ⟨Finite.of_surjective e e.surjective, e.symm.nonempty⟩

end StructureCompetition.MatrixPolynomial
