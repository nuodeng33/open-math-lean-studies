module

public import StructureCompetition.Components
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Covering.Basic

/-!
# Presentation Invariance (Theorem 2 of `INTRINSIC.md`)

Formalizes Theorem 2 unconditionally in general topology:
- For any continuous, open, surjective `q : P' → P`:
  - `openLocus (f ∘ q) = q ⁻¹' openLocus f`
  - `robustLocus (f ∘ q) = q ⁻¹' robustLocus f`
  - Every component of `R_{f ∘ q}` maps into a unique component of `R_f`.
  - `W_j(f) ≤ W_j(f ∘ q)` for all `j ≥ 1` and `W_∞(f ∘ q) = W_∞(f)`.
  - Full equality of distinct closed component outputs and all `W_j` whenever every
    component upstairs maps onto its target component downstairs.
- All three sufficient conditions for component surjectivity:
  (a) connected fibers, (b) proper `q`, and (c) covering map `q`.
- Counterexample showing open surjectivity alone does not suffice (`W_1` jumps from `0` to `1/2`).
-/

@[expose] public section

namespace StructureCompetition

section RangeHelper

lemma range_comp_of_surjective {P' P X : Type*} (f : P → X) {q : P' → P}
    (hq : Function.Surjective q) :
    Set.range (f ∘ q) = Set.range f := by
  ext x
  simp only [Set.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨p', rfl⟩; exact ⟨q p', rfl⟩
  · rintro ⟨p, rfl⟩
    obtain ⟨p', rfl⟩ := hq p
    exact ⟨p', rfl⟩

end RangeHelper

section Theorem2

variable {P' P X : Type*} [TopologicalSpace P'] [TopologicalSpace P] [TopologicalSpace X]

/-- Theorem 2 (locus identity for `O_f`): for continuous, open, surjective `q : P' → P`,
`O_{f ∘ q} = q⁻¹' O_f`. -/
theorem theorem2_openLocus_comp (f : P → X) {q : P' → P}
    (hq_cont : Continuous q) (hq_open : IsOpenMap q) (hq_surj : Function.Surjective q) :
    openLocus (f ∘ q) = q ⁻¹' openLocus f := by
  have hrange : closure (Set.range (f ∘ q)) = closure (Set.range f) := by
    rw [range_comp_of_surjective f hq_surj]
  ext p'
  simp only [openLocus, Set.mem_preimage, Set.mem_ofPred_eq, IsOpenAtInTarget, hrange]
  change (∀ U ∈ nhds p', (f ∘ q) '' U ∈ nhdsWithin (f (q p')) (closure (Set.range f))) ↔
    (∀ U ∈ nhds (q p'), f '' U ∈ nhdsWithin (f (q p')) (closure (Set.range f)))
  constructor
  · intro h U hU
    have hpre : q ⁻¹' U ∈ nhds p' := hq_cont.continuousAt hU
    have him := h (q ⁻¹' U) hpre
    have hEq : (f ∘ q) '' (q ⁻¹' U) = f '' U := by
      rw [Set.image_comp f q, Set.image_preimage_eq U hq_surj]
    rwa [hEq] at him
  · intro h V hV
    have hqV : q '' V ∈ nhds (q p') := hq_open.image_mem_nhds hV
    have him := h (q '' V) hqV
    rwa [Set.image_comp f q]

/-- Theorem 2 (locus identity for `R_f`): for continuous, open, surjective `q : P' → P`,
`R_{f ∘ q} = q⁻¹' R_f`. -/
theorem theorem2_robustLocus_comp (f : P → X) {q : P' → P}
    (hq_cont : Continuous q) (hq_open : IsOpenMap q) (hq_surj : Function.Surjective q) :
    robustLocus (f ∘ q) = q ⁻¹' robustLocus f := by
  unfold robustLocus
  rw [theorem2_openLocus_comp f hq_cont hq_open hq_surj]
  apply le_antisymm
  · intro p' hp'
    have hopen : IsOpen (q '' interior (q ⁻¹' openLocus f)) :=
      hq_open _ isOpen_interior
    have hsub : q '' interior (q ⁻¹' openLocus f) ⊆ openLocus f := by
      rintro _ ⟨x', hx', rfl⟩
      exact interior_subset (s := q ⁻¹' openLocus f) hx'
    exact interior_maximal hsub hopen ⟨p', hp', rfl⟩
  · exact interior_maximal (Set.preimage_mono interior_subset) (isOpen_interior.preimage hq_cont)

/-- Every connected component of `R_{f ∘ q}` maps under `q` into a unique connected
component of `R_f`. -/
theorem theorem2_component_maps_into (f : P → X) {q : P' → P}
    (hq_cont : Continuous q) (hq_open : IsOpenMap q) (hq_surj : Function.Surjective q)
    (c' : ConnectedComponents (robustLocus (f ∘ q))) :
    ∃! c : ConnectedComponents (robustLocus f),
      q '' componentSet (f ∘ q) c' ⊆ componentSet f c := by
  have hR := theorem2_robustLocus_comp f hq_cont hq_open hq_surj
  have him_conn : IsConnected (q '' componentSet (f ∘ q) c') :=
    (isConnected_componentSet (f ∘ q) c').image q hq_cont.continuousOn
  have him_sub : q '' componentSet (f ∘ q) c' ⊆ robustLocus f := by
    rintro _ ⟨p', hp', rfl⟩
    have : p' ∈ robustLocus (f ∘ q) := componentSet_subset_robustLocus (f ∘ q) c' hp'
    rw [hR] at this
    exact this
  obtain ⟨c, hc⟩ := connected_subset_robustLocus_subset_component f him_conn him_sub
  refine ⟨c, hc, fun c₂ hc₂ => ?_⟩
  by_contra hne
  obtain ⟨y, hy⟩ := him_conn.nonempty
  exact Set.disjoint_left.mp (componentSet_disjoint_of_ne f hne) (hc₂ hy) (hc hy)

/-- Theorem 2 (monotonicity of errors & equality under component surjectivity). -/
theorem theorem2_errors {X : Type*} [PseudoMetricSpace X] (f : P → X) {q : P' → P}
    (hq_cont : Continuous q) (hq_open : IsOpenMap q) (hq_surj : Function.Surjective q)
    {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    [Nonempty (ConnectedComponents (robustLocus f))]
    [Nonempty (ConnectedComponents (robustLocus (f ∘ q)))] :
    (∀ j ≥ 1,
      W (fun c => f '' componentSet f c) K j ≤
      W (fun c' => (f ∘ q) '' componentSet (f ∘ q) c') K j) ∧
    W_inf (fun c' => (f ∘ q) '' componentSet (f ∘ q) c') K =
      W_inf (fun c => f '' componentSet f c) K ∧
    ((∀ c' : ConnectedComponents (robustLocus (f ∘ q)),
        ∃ c : ConnectedComponents (robustLocus f),
          q '' componentSet (f ∘ q) c' = componentSet f c) →
      Set.range (fun c' => closure ((f ∘ q) '' componentSet (f ∘ q) c')) =
        Set.range (fun c => closure (f '' componentSet f c)) ∧
      ∀ j ≥ 1,
        W (fun c' => (f ∘ q) '' componentSet (f ∘ q) c') K j =
        W (fun c => f '' componentSet f c) K j) := by
  have hR := theorem2_robustLocus_comp f hq_cont hq_open hq_surj
  have hdom1 : ∀ c' : ConnectedComponents (robustLocus (f ∘ q)),
      ∃ c : ConnectedComponents (robustLocus f),
        closedAttainable (fun c' => (f ∘ q) '' componentSet (f ∘ q) c') c' ⊆
        closedAttainable (fun c => f '' componentSet f c) c := by
    intro c'
    obtain ⟨c, hc, -⟩ := theorem2_component_maps_into f hq_cont hq_open hq_surj c'
    refine ⟨c, closure_mono ?_⟩
    dsimp only
    rw [Set.image_comp f q]
    exact Set.image_mono hc
  have hW_ge : ∀ j ≥ 1,
      W (fun c => f '' componentSet f c) K j ≤
      W (fun c' => (f ∘ q) '' componentSet (f ∘ q) c') K j := by
    intro j hj
    exact W_le_of_domination
      (fun c' => (f ∘ q) '' componentSet (f ∘ q) c')
      (fun c => f '' componentSet f c)
      hK hKne (fun c' => (componentSet_nonempty (f ∘ q) c').image _) hdom1 hj
  have hWinf_eq :
      W_inf (fun c' => (f ∘ q) '' componentSet (f ∘ q) c') K =
      W_inf (fun c => f '' componentSet f c) K := by
    unfold W_inf globalClosure
    rw [← Set.image_iUnion, iUnion_componentSet (f ∘ q),
      ← Set.image_iUnion, iUnion_componentSet f, hR,
      Set.image_comp f q, Set.image_preimage_eq _ hq_surj]
  refine ⟨hW_ge, hWinf_eq, fun hsurj_comp => ?_⟩
  have hlift : ∀ c : ConnectedComponents (robustLocus f),
      ∃ c' : ConnectedComponents (robustLocus (f ∘ q)),
        q '' componentSet (f ∘ q) c' = componentSet f c := by
    intro c
    obtain ⟨p, hpC⟩ := componentSet_nonempty f c
    obtain ⟨p', rfl⟩ := hq_surj p
    have hpR : q p' ∈ robustLocus f := componentSet_subset_robustLocus f c hpC
    have hp'R : p' ∈ robustLocus (f ∘ q) := hR ▸ hpR
    let c' : ConnectedComponents (robustLocus (f ∘ q)) := ConnectedComponents.mk ⟨p', hp'R⟩
    obtain ⟨c₂, hc₂⟩ := hsurj_comp c'
    have hmem : q p' ∈ componentSet f c₂ := hc₂ ▸ ⟨p', ⟨hp'R, rfl⟩, rfl⟩
    have hceq : c₂ = c := by
      by_contra hne
      exact Set.disjoint_left.mp (componentSet_disjoint_of_ne f hne) hmem hpC
    exact ⟨c', hceq ▸ hc₂⟩
  have hrange_eq :
      Set.range (fun c' => closure ((f ∘ q) '' componentSet (f ∘ q) c')) =
      Set.range (fun c => closure (f '' componentSet f c)) := by
    ext B
    constructor
    · rintro ⟨c', rfl⟩
      obtain ⟨c, hc⟩ := hsurj_comp c'
      refine ⟨c, ?_⟩
      dsimp only
      rw [Set.image_comp f q, hc]
    · rintro ⟨c, rfl⟩
      obtain ⟨c', hc'⟩ := hlift c
      refine ⟨c', ?_⟩
      dsimp only
      rw [Set.image_comp f q, hc']
  refine ⟨hrange_eq, fun j hj => ?_⟩
  have hdom2 : ∀ c : ConnectedComponents (robustLocus f),
      ∃ c' : ConnectedComponents (robustLocus (f ∘ q)),
        closedAttainable (fun c => f '' componentSet f c) c ⊆
        closedAttainable (fun c' => (f ∘ q) '' componentSet (f ∘ q) c') c' := by
    intro c
    obtain ⟨c', hc'⟩ := hlift c
    refine ⟨c', ?_⟩
    unfold closedAttainable
    dsimp only
    rw [Set.image_comp f q, hc']
  exact le_antisymm
    (W_le_of_domination
      (fun c => f '' componentSet f c)
      (fun c' => (f ∘ q) '' componentSet (f ∘ q) c')
      hK hKne (fun c => (componentSet_nonempty f c).image _) hdom2 hj)
    (hW_ge j hj)

/-- Helper: if `S` is preconnected, `S ⊆ U ∪ V` with `U, V` open and `S ∩ (U ∩ V) = ∅`,
then `S ⊆ U` or `S ⊆ V`. -/
lemma isPreconnected_subset_left_or_right {α : Type*} [TopologicalSpace α]
    {S U V : Set α} (hS : IsPreconnected S) (hU : IsOpen U) (hV : IsOpen V)
    (hsub : S ⊆ U ∪ V) (hdisj : S ∩ (U ∩ V) = ∅) : S ⊆ U ∨ S ⊆ V := by
  by_contra h
  rw [not_or, Set.not_subset, Set.not_subset] at h
  obtain ⟨⟨x, hxS, hxU⟩, ⟨y, hyS, hyV⟩⟩ := h
  have hmeetU : (S ∩ U).Nonempty := by
    rcases hsub hyS with hyU | hyV'
    · exact ⟨y, hyS, hyU⟩
    · exact absurd hyV' hyV
  have hmeetV : (S ∩ V).Nonempty := by
    rcases hsub hxS with hxU' | hxV
    · exact absurd hxU' hxU
    · exact ⟨x, hxS, hxV⟩
  obtain ⟨z, hz⟩ := hS U V hU hV hsub hmeetU hmeetV
  rw [hdisj] at hz
  exact hz

/-- Sufficient condition (a) for Theorem 2: connected fibers imply every component upstairs
maps onto its target component downstairs. -/
theorem component_surj_of_connected_fibers (f : P → X) {q : P' → P}
    (hq_cont : Continuous q) (hq_open : IsOpenMap q) (hq_surj : Function.Surjective q)
    (hfib : ∀ p : P, IsConnected (q ⁻¹' {p}))
    (c' : ConnectedComponents (robustLocus (f ∘ q))) :
    ∃ c : ConnectedComponents (robustLocus f),
      q '' componentSet (f ∘ q) c' = componentSet f c := by
  have hR := theorem2_robustLocus_comp f hq_cont hq_open hq_surj
  obtain ⟨c, hc_sub, -⟩ := theorem2_component_maps_into f hq_cont hq_open hq_surj c'
  refine ⟨c, ?_⟩
  have hpre_conn : IsConnected (q ⁻¹' componentSet f c) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨p, hp⟩ := componentSet_nonempty f c
      obtain ⟨p', rfl⟩ := hq_surj p
      exact ⟨p', hp⟩
    · intro U V hU hV hsub hmeetU hmeetV
      have hU_open : IsOpen (q '' U) := hq_open U hU
      have hV_open : IsOpen (q '' V) := hq_open V hV
      have hC_sub : componentSet f c ⊆ q '' U ∪ q '' V := by
        intro p hpC
        obtain ⟨p', rfl⟩ := hq_surj p
        rcases hsub hpC with hp'U | hp'V
        · exact Or.inl ⟨p', hp'U, rfl⟩
        · exact Or.inr ⟨p', hp'V, rfl⟩
      have hC_meetU : (componentSet f c ∩ q '' U).Nonempty := by
        obtain ⟨p', hp'C, hp'U⟩ := hmeetU
        exact ⟨q p', hp'C, p', hp'U, rfl⟩
      have hC_meetV : (componentSet f c ∩ q '' V).Nonempty := by
        obtain ⟨p', hp'C, hp'V⟩ := hmeetV
        exact ⟨q p', hp'C, p', hp'V, rfl⟩
      obtain ⟨y, hyC, ⟨p₁, hp₁U, rfl⟩, ⟨p₂, hp₂V, hp₂eq⟩⟩ :=
        (isConnected_componentSet f c).isPreconnected (q '' U) (q '' V) hU_open hV_open
          hC_sub hC_meetU hC_meetV
      have hfib_sub : q ⁻¹' {q p₁} ⊆ U ∪ V := fun x hx =>
        hsub (show q x ∈ componentSet f c by
          rw [Set.mem_preimage, Set.mem_singleton_iff] at hx; rw [hx]; exact hyC)
      obtain ⟨x, hx_fib, hxU, hxV⟩ :=
        (hfib (q p₁)).isPreconnected U V hU hV hfib_sub
          ⟨p₁, rfl, hp₁U⟩ ⟨p₂, hp₂eq, hp₂V⟩
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hx_fib
      exact ⟨x, show q x ∈ componentSet f c by rw [hx_fib]; exact hyC, hxU, hxV⟩
  have hpre_sub_R : q ⁻¹' componentSet f c ⊆ robustLocus (f ∘ q) := by
    rw [hR]
    exact Set.preimage_mono (componentSet_subset_robustLocus f c)
  obtain ⟨c'₂, hpre_sub_c'₂⟩ :=
    connected_subset_robustLocus_subset_component (f ∘ q) hpre_conn hpre_sub_R
  have hc'_eq : c'₂ = c' := by
    obtain ⟨p', hp'⟩ := componentSet_nonempty (f ∘ q) c'
    have hp'_pre : p' ∈ q ⁻¹' componentSet f c := hc_sub ⟨p', hp', rfl⟩
    by_contra hne
    exact Set.disjoint_left.mp (componentSet_disjoint_of_ne (f ∘ q) hne)
      (hpre_sub_c'₂ hp'_pre) hp'
  have hEq : q ⁻¹' componentSet f c ⊆ componentSet (f ∘ q) c' := hc'_eq ▸ hpre_sub_c'₂
  apply Set.Subset.antisymm hc_sub
  intro p hpC
  obtain ⟨p', rfl⟩ := hq_surj p
  exact ⟨p', hEq hpC, rfl⟩

/-- Sufficient condition (b) for Theorem 2: if `q` is proper and the upstairs component `C'`
is open in `P'`, then `q '' C' = C`. -/
theorem component_surj_of_isProperMap (f : P → X) {q : P' → P}
    (hq_open : IsOpenMap q) (hq_surj : Function.Surjective q)
    (hq_prop : IsProperMap q)
    (c' : ConnectedComponents (robustLocus (f ∘ q)))
    (hc'_open : IsOpen (componentSet (f ∘ q) c')) :
    ∃ c : ConnectedComponents (robustLocus f),
      q '' componentSet (f ∘ q) c' = componentSet f c := by
  have hq_cont : Continuous q := hq_prop.continuous
  have hR := theorem2_robustLocus_comp f hq_cont hq_open hq_surj
  obtain ⟨c, hc_sub, -⟩ := theorem2_component_maps_into f hq_cont hq_open hq_surj c'
  refine ⟨c, ?_⟩
  have hc'_closed_in_R : closure (componentSet (f ∘ q) c') ∩ robustLocus (f ∘ q) ⊆
      componentSet (f ∘ q) c' := by
    rintro p' ⟨hp'_cl, hp'_R⟩
    obtain ⟨x', -, hx'_eq⟩ := componentSet_eq_image_connectedComponent (f ∘ q) c'
    have hclosed_cc : IsClosed (connectedComponent x') := isClosed_connectedComponent
    have hp'_mem : (⟨p', hp'_R⟩ : robustLocus (f ∘ q)) ∈ connectedComponent x' := by
      rw [← hclosed_cc.closure_eq]
      rw [mem_closure_iff]
      intro U hU hp'U
      have hU_open : IsOpen (Subtype.val '' U : Set P') :=
        (isOpen_robustLocus (f ∘ q)).isOpenMap_subtypeVal U hU
      have hmeet := mem_closure_iff.mp hp'_cl (Subtype.val '' U) hU_open ⟨⟨p', hp'_R⟩, hp'U, rfl⟩
      obtain ⟨y', ⟨⟨y, hyR⟩, hyU, rfl⟩, hyC'⟩ := hmeet
      rw [hx'_eq] at hyC'
      obtain ⟨⟨z, hzR⟩, hzcc, hzy⟩ := hyC'
      have : (⟨y, hyR⟩ : robustLocus (f ∘ q)) = ⟨z, hzR⟩ := Subtype.ext hzy.symm
      exact ⟨⟨y, hyR⟩, hyU, this ▸ hzcc⟩
    rw [hx'_eq]
    exact ⟨⟨p', hp'_R⟩, hp'_mem, rfl⟩
  have him_open : IsOpen (q '' componentSet (f ∘ q) c') := hq_open _ hc'_open
  have him_cl_closed : IsClosed (q '' closure (componentSet (f ∘ q) c')) :=
    hq_prop.isClosedMap _ isClosed_closure
  have him_eq_inter : q '' componentSet (f ∘ q) c' =
      q '' closure (componentSet (f ∘ q) c') ∩ componentSet f c := by
    apply Set.Subset.antisymm
    · intro y hy
      exact ⟨Set.image_mono subset_closure hy, hc_sub hy⟩
    · rintro y ⟨⟨p', hp'_cl, rfl⟩, hqp'_C⟩
      have hp'_R : p' ∈ robustLocus (f ∘ q) := by
        rw [hR]
        exact componentSet_subset_robustLocus f c hqp'_C
      exact ⟨p', hc'_closed_in_R ⟨hp'_cl, hp'_R⟩, rfl⟩
  have hdisj : componentSet f c ∩
      (q '' componentSet (f ∘ q) c' ∩ (q '' closure (componentSet (f ∘ q) c'))ᶜ) = ∅ := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hy1 hy2
    exact hy2 (Set.image_mono subset_closure hy1)
  have hcov : componentSet f c ⊆
      q '' componentSet (f ∘ q) c' ∪ (q '' closure (componentSet (f ∘ q) c'))ᶜ := by
    intro y hyC
    by_cases h : y ∈ q '' closure (componentSet (f ∘ q) c')
    · exact Or.inl (him_eq_inter ▸ ⟨h, hyC⟩)
    · exact Or.inr h
  rcases isPreconnected_subset_left_or_right (isConnected_componentSet f c).isPreconnected
      him_open him_cl_closed.isOpen_compl hcov hdisj with hsub1 | hsub2
  · exact Set.Subset.antisymm hc_sub hsub1
  · exfalso
    obtain ⟨p', hp'⟩ := componentSet_nonempty (f ∘ q) c'
    have hyC : q p' ∈ componentSet f c := hc_sub ⟨p', hp', rfl⟩
    exact hsub2 hyC ⟨p', subset_closure hp', rfl⟩

/-- Corollary of (b) when `P'` is locally connected. -/
theorem component_surj_of_isProperMap_locallyConnected [LocallyConnectedSpace P'] (f : P → X)
    {q : P' → P} (hq_open : IsOpenMap q) (hq_surj : Function.Surjective q)
    (hq_prop : IsProperMap q) (c' : ConnectedComponents (robustLocus (f ∘ q))) :
    ∃ c : ConnectedComponents (robustLocus f),
      q '' componentSet (f ∘ q) c' = componentSet f c :=
  component_surj_of_isProperMap f hq_open hq_surj hq_prop c' (isOpen_componentSet (f ∘ q) c')

/-- Sufficient condition (c) for Theorem 2: if `q` is a covering map and `P` is locally
connected (in particular, locally path connected), then every component upstairs maps onto
its target component downstairs. -/
theorem component_surj_of_isCoveringMap [LocallyConnectedSpace P] (f : P → X) {q : P' → P}
    (hq_cov : IsCoveringMap q) (hq_surj : Function.Surjective q)
    (c' : ConnectedComponents (robustLocus (f ∘ q))) :
    ∃ c : ConnectedComponents (robustLocus f),
      q '' componentSet (f ∘ q) c' = componentSet f c := by
  have hq_cont : Continuous q := hq_cov.continuous
  have hq_open : IsOpenMap q := hq_cov.isOpenMap
  have hR := theorem2_robustLocus_comp f hq_cont hq_open hq_surj
  obtain ⟨c, hc_sub, -⟩ := theorem2_component_maps_into f hq_cont hq_open hq_surj c'
  refine ⟨c, ?_⟩
  have hC_open : IsOpen (componentSet f c) := isOpen_componentSet f c
  have hlocal : ∀ y ∈ componentSet f c, ∃ V : Set P, IsOpen V ∧ y ∈ V ∧ V ⊆ componentSet f c ∧
      ((V ∩ q '' componentSet (f ∘ q) c').Nonempty → V ⊆ q '' componentSet (f ∘ q) c') := by
    intro y hyC
    have : Nonempty (q ⁻¹' {y}) := by
      obtain ⟨p', hp'⟩ := hq_surj y
      exact ⟨⟨p', hp'⟩⟩
    let t := (hq_cov y).toTrivialization
    have hy_base : y ∈ t.baseSet := (hq_cov y).mem_toTrivialization_baseSet
    have hnbhd : t.baseSet ∩ componentSet f c ∈ nhds y :=
      (t.open_baseSet.inter hC_open).mem_nhds ⟨hy_base, hyC⟩
    obtain ⟨V, hV_sub, hV_open, hyV, hV_conn⟩ :=
      (locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp ‹LocallyConnectedSpace P›)
        y (t.baseSet ∩ componentSet f c) hnbhd
    refine ⟨V, hV_open, hyV, hV_sub.trans Set.inter_subset_right, ?_⟩
    rintro ⟨z, hzV, ⟨x', hx'C', rfl⟩⟩
    have hx'_src : x' ∈ t.source := by
      rw [t.source_eq]
      exact (hV_sub hzV).1
    let i : q ⁻¹' {y} := (t x').2
    let s : P → P' := fun w => t.toOpenPartialHomeomorph.symm (w, i)
    have hs_cont : ContinuousOn s V := by
      have hpair : ContinuousOn (fun w : P => (w, i)) V :=
        continuousOn_id.prodMk continuousOn_const
      have hmaps : Set.MapsTo (fun w : P => (w, i)) V t.target := by
        intro w hwV
        rw [t.target_eq]
        exact ⟨(hV_sub hwV).1, Set.mem_univ i⟩
      exact t.toOpenPartialHomeomorph.continuousOn_symm.comp hpair hmaps
    have hsV_conn : IsConnected (s '' V) := hV_conn.image s hs_cont
    have hqs : ∀ w ∈ V, q (s w) = w := by
      intro w hwV
      have hw_base : w ∈ t.baseSet := (hV_sub hwV).1
      have hmem_tgt : (w, i) ∈ t.target := by
        rw [t.target_eq]
        exact ⟨hw_base, Set.mem_univ i⟩
      have hmem_src : s w ∈ t.source := t.toOpenPartialHomeomorph.map_target hmem_tgt
      have hproj := t.proj_toFun (s w) hmem_src
      have hrt : t (s w) = (w, i) := t.toOpenPartialHomeomorph.right_inv hmem_tgt
      calc q (s w) = (t (s w)).1 := hproj.symm
        _ = w := by rw [hrt]
    have hsV_sub_R : s '' V ⊆ robustLocus (f ∘ q) := by
      rintro _ ⟨w, hwV, rfl⟩
      rw [hR]
      show q (s w) ∈ robustLocus f
      rw [hqs w hwV]
      exact componentSet_subset_robustLocus f c ((hV_sub hwV).2)
    have hx'_mem : x' ∈ s '' V := by
      refine ⟨q x', hzV, ?_⟩
      change t.toOpenPartialHomeomorph.symm (q x', (t x').2) = x'
      have hproj : (t x').1 = q x' := t.proj_toFun x' hx'_src
      have hpair : (q x', (t x').2) = t x' := Prod.ext hproj.symm rfl
      rw [hpair]
      exact t.toOpenPartialHomeomorph.left_inv hx'_src
    obtain ⟨c'₂, hsV_sub_c'₂⟩ :=
      connected_subset_robustLocus_subset_component (f ∘ q) hsV_conn hsV_sub_R
    have hc'_eq : c'₂ = c' := by
      by_contra hne
      exact Set.disjoint_left.mp (componentSet_disjoint_of_ne (f ∘ q) hne)
        (hsV_sub_c'₂ hx'_mem) hx'C'
    have hsV_sub_C' : s '' V ⊆ componentSet (f ∘ q) c' := hc'_eq ▸ hsV_sub_c'₂
    intro w hwV
    exact ⟨s w, hsV_sub_C' ⟨w, hwV, rfl⟩, hqs w hwV⟩
  have h1_open : IsOpen (q '' componentSet (f ∘ q) c') := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨V, hV_open, hyV, -, hV_imp⟩ := hlocal y (hc_sub hy)
    exact Filter.mem_of_superset (hV_open.mem_nhds hyV) (hV_imp ⟨y, hyV, hy⟩)
  have h2_open : IsOpen (componentSet f c \ q '' componentSet (f ∘ q) c') := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hyC, hy_not⟩
    obtain ⟨V, hV_open, hyV, hV_subC, hV_imp⟩ := hlocal y hyC
    refine Filter.mem_of_superset (hV_open.mem_nhds hyV) ?_
    intro w hwV
    refine ⟨hV_subC hwV, fun hw_im => ?_⟩
    exact hy_not (hV_imp ⟨w, hwV, hw_im⟩ hyV)
  have hcov : componentSet f c ⊆
      q '' componentSet (f ∘ q) c' ∪ (componentSet f c \ q '' componentSet (f ∘ q) c') := by
    intro y hyC
    by_cases h : y ∈ q '' componentSet (f ∘ q) c'
    · exact Or.inl h
    · exact Or.inr ⟨hyC, h⟩
  have hdisj : componentSet f c ∩
      (q '' componentSet (f ∘ q) c' ∩ (componentSet f c \ q '' componentSet (f ∘ q) c')) = ∅ := by
    ext y
    simp
  rcases isPreconnected_subset_left_or_right (isConnected_componentSet f c).isPreconnected
      h1_open h2_open hcov hdisj with hsub1 | hsub2
  · exact Set.Subset.antisymm hc_sub hsub1
  · exfalso
    obtain ⟨p', hp'⟩ := componentSet_nonempty (f ∘ q) c'
    have hyC : q p' ∈ componentSet f c := hc_sub ⟨p', hp', rfl⟩
    exact (hsub2 hyC).2 ⟨p', hp', rfl⟩

end Theorem2

section OpenSurjectiveCounterexample

/-- Counterexample from §2: open surjectivity alone does not preserve `W_1`.
Project `P' = (-∞, 1/2) ⊕ (-1/2, ∞)` onto `P = ℝ` with `f = id` and `K = {-1, 1}`.
Then `q` is continuous, open, and surjective, `W_1` downstairs is `0`, while `W_1` upstairs
(over the two components) is `1/2`. -/
theorem open_surjective_counterexample :
    let U₁ : Set ℝ := Set.Iio (1 / 2 : ℝ)
    let U₂ : Set ℝ := Set.Ioi (-1 / 2 : ℝ)
    let q : U₁ ⊕ U₂ → ℝ := Sum.elim Subtype.val Subtype.val
    let K : Set ℝ := {-1, 1}
    Continuous q ∧ IsOpenMap q ∧ Function.Surjective q ∧
    W (fun _ : Unit => (Set.univ : Set ℝ)) K 1 = 0 ∧
    W (fun b : Bool => if b then U₁ else U₂) K 1 = 1 / 2 := by
  intro U₁ U₂ q K
  have hU₁_open : IsOpen U₁ := isOpen_Iio
  have hU₂_open : IsOpen U₂ := isOpen_Ioi
  have hq_cont : Continuous q := continuous_subtypeVal.sumElim continuous_subtypeVal
  have hq_open : IsOpenMap q := by
    intro W hW
    rw [isOpen_sum_iff] at hW
    have heq : q '' W = (Subtype.val '' (Sum.inl ⁻¹' W)) ∪ (Subtype.val '' (Sum.inr ⁻¹' W)) := by
      ext x
      simp only [Set.mem_image, Set.mem_union, Set.mem_preimage]
      constructor
      · rintro ⟨a | b, hab, rfl⟩
        · exact Or.inl ⟨a, hab, rfl⟩
        · exact Or.inr ⟨b, hab, rfl⟩
      · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
        · exact ⟨Sum.inl a, ha, rfl⟩
        · exact ⟨Sum.inr b, hb, rfl⟩
    rw [heq]
    exact (hU₁_open.isOpenMap_subtypeVal _ hW.1).union (hU₂_open.isOpenMap_subtypeVal _ hW.2)
  have hq_surj : Function.Surjective q := by
    intro x
    by_cases hx : x < 1 / 2
    · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
    · have hx' : (-1 / 2 : ℝ) < x := by linarith
      exact ⟨Sum.inr ⟨x, hx'⟩, rfl⟩
  have hK : IsCompact K := (Set.finite_singleton (1 : ℝ)).insert (-1) |>.isCompact
  have hKne : K.Nonempty := ⟨1, by simp [K]⟩
  have hW_down : W (fun _ : Unit => (Set.univ : Set ℝ)) K 1 = 0 := by
    apply le_antisymm
    · refine (W_le_menuErr _ hK hKne {()} (Finset.singleton_nonempty ()) (by simp)).trans ?_
      rw [menuErr_le_iff _ hKne {()} (Finset.singleton_nonempty ()) 0 hK]
      intro x _
      simp only [menuPointErr, Finset.inf'_singleton, strategyErr, closedAttainable, closure_univ]
      rw [Metric.infDist_zero_of_mem (Set.mem_univ x)]
    · apply le_csInf (W_set_nonempty _ K le_rfl)
      rintro r ⟨T, hT, -, rfl⟩
      exact menuErr_nonneg _ hK hKne T hT
  have hW_up : W (fun b : Bool => if b then U₁ else U₂) K 1 = 1 / 2 := by
    apply le_antisymm
    · refine (W_le_menuErr _ hK hKne {true} (Finset.singleton_nonempty true) (by simp)).trans ?_
      rw [menuErr_le_iff _ hKne {true} (Finset.singleton_nonempty true) (1 / 2) hK]
      intro x hxK
      simp only [menuPointErr, Finset.inf'_singleton, strategyErr, closedAttainable, ite_true]
      have hcl : closure U₁ = Set.Iic (1 / 2 : ℝ) := closure_Iio (1 / 2 : ℝ)
      rw [hcl]
      rcases hxK with rfl | rfl
      · rw [Metric.infDist_zero_of_mem (by norm_num : (-1 : ℝ) ∈ Set.Iic (1 / 2))]
        norm_num
      · calc Metric.infDist (1 : ℝ) (Set.Iic (1 / 2 : ℝ))
            ≤ dist (1 : ℝ) (1 / 2 : ℝ) := Metric.infDist_le_dist_of_mem (le_rfl : (1 / 2 : ℝ) ∈ Set.Iic (1 / 2))
          _ = 1 / 2 := by rw [Real.dist_eq]; norm_num
    · apply le_csInf (W_set_nonempty _ K le_rfl)
      rintro r ⟨T, hT, hcard, rfl⟩
      have hcard1 : T.card = 1 := le_antisymm hcard (Finset.card_pos.mpr hT)
      obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hcard1
      cases b
      · have hm1K : (-1 : ℝ) ∈ K := by simp [K]
        refine le_trans ?_ (menuPointErr_le_menuErr _ hK {false} hT hm1K)
        simp only [menuPointErr, Finset.inf'_singleton, strategyErr, closedAttainable,
          Bool.false_eq_true, ite_false]
        have hcl : closure U₂ = Set.Ici (-1 / 2 : ℝ) := closure_Ioi (-1 / 2 : ℝ)
        rw [hcl]
        refine (Metric.le_infDist ⟨-1 / 2, le_rfl⟩).mpr fun y hy => ?_
        rw [Real.dist_eq, abs_of_nonpos (by linarith [Set.mem_Ici.mp hy])]
        linarith [Set.mem_Ici.mp hy]
      · have h1K : (1 : ℝ) ∈ K := by simp [K]
        refine le_trans ?_ (menuPointErr_le_menuErr _ hK {true} hT h1K)
        simp only [menuPointErr, Finset.inf'_singleton, strategyErr, closedAttainable, ite_true]
        have hcl : closure U₁ = Set.Iic (1 / 2 : ℝ) := closure_Iio (1 / 2 : ℝ)
        rw [hcl]
        refine (Metric.le_infDist ⟨1 / 2, le_rfl⟩).mpr fun y hy => ?_
        rw [Real.dist_eq, abs_of_nonneg (by linarith [Set.mem_Iic.mp hy])]
        linarith [Set.mem_Iic.mp hy]
  exact ⟨hq_cont, hq_open, hq_surj, hW_down, hW_up⟩

end OpenSurjectiveCounterexample

end StructureCompetition
