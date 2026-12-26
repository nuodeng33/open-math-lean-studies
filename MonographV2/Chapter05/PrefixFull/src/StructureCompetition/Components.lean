module

public import StructureCompetition.FiniteCover
public import StructureCompetition.OpenLocus
public import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Components of the Robust Locus and Theorem 1 (Maximal Strategies)

Formalizes Theorem 1 of `StructureCompetition/INTRINSIC.md` under explicit topological
hypotheses (separating the pure topological theorem from Hardt semialgebraic triviality
without introducing any axioms):
- Connected components `componentSet f c` of `R_f`.
- Under `[LocallyPathConnectedSpace P]`, each component of `R_f` is open in `P` and
  path connected.
- Under finiteness of `ConnectedComponents (robustLocus f)` and density of `f(R_f)` in `L`,
  the closed component outputs `closure (f '' C)` cover `L`.
- For any family `A` confined to continuous changes in `R_f` (even infinitely many members,
  and even allowing limit points in component closures), every `W_j` is at least the component
  `W_j`, and when `⋃ h, f '' A h` is dense in `L`, `W_∞` is unchanged and `Γ` is at least
  the component `Γ`, with both bounds attained by the components themselves.
-/

@[expose] public section

namespace StructureCompetition

section Components

variable {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]

/-- Connected component of `R_f` indexed by `c : ConnectedComponents (robustLocus f)`,
viewed as a subset of `P`. -/
def componentSet (f : P → X) (c : ConnectedComponents (robustLocus f)) : Set P :=
  { p | ∃ hp : p ∈ robustLocus f, ConnectedComponents.mk ⟨p, hp⟩ = c }

lemma componentSet_subset_robustLocus (f : P → X) (c : ConnectedComponents (robustLocus f)) :
    componentSet f c ⊆ robustLocus f :=
  fun _ ⟨hp, _⟩ => hp

lemma componentSet_nonempty (f : P → X) (c : ConnectedComponents (robustLocus f)) :
    (componentSet f c).Nonempty := by
  obtain ⟨⟨p, hp⟩, rfl⟩ := Quotient.exists_rep c
  exact ⟨p, hp, rfl⟩

lemma componentSet_eq_image_connectedComponent (f : P → X)
    (c : ConnectedComponents (robustLocus f)) :
    ∃ x : robustLocus f, ConnectedComponents.mk x = c ∧
      componentSet f c = Subtype.val '' connectedComponent x := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep c
  refine ⟨x, rfl, ?_⟩
  ext p
  constructor
  · rintro ⟨hp, hmk⟩
    refine ⟨⟨p, hp⟩, ?_, rfl⟩
    exact ConnectedComponents.coe_eq_coe'.mp hmk
  · rintro ⟨⟨q, hq⟩, hqmem, rfl⟩
    refine ⟨hq, ?_⟩
    exact ConnectedComponents.coe_eq_coe'.mpr hqmem

lemma isConnected_componentSet (f : P → X) (c : ConnectedComponents (robustLocus f)) :
    IsConnected (componentSet f c) := by
  obtain ⟨x, -, heq⟩ := componentSet_eq_image_connectedComponent f c
  rw [heq]
  exact isConnected_connectedComponent.image Subtype.val continuous_subtypeVal.continuousOn

lemma iUnion_componentSet (f : P → X) :
    (⋃ c : ConnectedComponents (robustLocus f), componentSet f c) = robustLocus f := by
  ext p
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, hp, -⟩; exact hp
  · intro hp
    exact Set.mem_iUnion.mpr ⟨ConnectedComponents.mk ⟨p, hp⟩, hp, rfl⟩

lemma componentSet_disjoint_of_ne (f : P → X)
    {c₁ c₂ : ConnectedComponents (robustLocus f)} (hne : c₁ ≠ c₂) :
    Disjoint (componentSet f c₁) (componentSet f c₂) := by
  rw [Set.disjoint_left]
  rintro p ⟨_, h₁⟩ ⟨_, h₂⟩
  exact hne (h₁.symm.trans h₂)

lemma connected_subset_robustLocus_subset_component (f : P → X) {A : Set P}
    (hA_conn : IsConnected A) (hA_sub : A ⊆ robustLocus f) :
    ∃ c : ConnectedComponents (robustLocus f), A ⊆ componentSet f c := by
  obtain ⟨p₀, hp₀A⟩ := hA_conn.nonempty
  let x₀ : robustLocus f := ⟨p₀, hA_sub hp₀A⟩
  refine ⟨ConnectedComponents.mk x₀, fun p hpA => ?_⟩
  refine ⟨hA_sub hpA, ?_⟩
  have hpre_pre : IsPreconnected ((Subtype.val : robustLocus f → P) ⁻¹' A) := by
    have hind : Topology.IsInducing (Subtype.val : robustLocus f → P) :=
      Topology.IsInducing.subtypeVal
    rw [← hind.isPreconnected_image]
    have him : Subtype.val '' ((Subtype.val : robustLocus f → P) ⁻¹' A) = A := by
      rw [Subtype.image_preimage_val, Set.inter_eq_right.mpr hA_sub]
    rw [him]
    exact hA_conn.isPreconnected
  have hsub_cc : (Subtype.val : robustLocus f → P) ⁻¹' A ⊆ connectedComponent x₀ :=
    hpre_pre.subset_connectedComponent hp₀A
  exact ConnectedComponents.coe_eq_coe'.mpr (hsub_cc hpA)

/-- Under local connectedness of `P`, every connected component of `R_f` is open in `P`. -/
theorem isOpen_componentSet [LocallyConnectedSpace P] (f : P → X)
    (c : ConnectedComponents (robustLocus f)) :
    IsOpen (componentSet f c) := by
  have : LocallyConnectedSpace (robustLocus f) :=
    (isOpen_robustLocus f).locallyConnectedSpace
  obtain ⟨x, -, heq⟩ := componentSet_eq_image_connectedComponent f c
  rw [heq]
  exact (isOpen_robustLocus f).isOpenMap_subtypeVal _ isOpen_connectedComponent

/-- Theorem 1 (openness and path connectedness): under `[LocallyPathConnectedSpace P]`,
every connected component of `R_f` is open in `P` and path connected. -/
theorem theorem1_component_isOpen_isPathConnected [LocallyPathConnectedSpace P]
    (f : P → X) (c : ConnectedComponents (robustLocus f)) :
    IsOpen (componentSet f c) ∧ IsPathConnected (componentSet f c) := by
  have hopen : IsOpen (componentSet f c) := isOpen_componentSet f c
  exact ⟨hopen, hopen.isConnected_iff_isPathConnected.mp (isConnected_componentSet f c)⟩

/-- Theorem 1 (cover part): when `R_f` has finitely many connected components and
`f(R_f)` is dense in `L = closure (range f)`, the closed component outputs cover `L`. -/
theorem theorem1_closed_outputs_cover (f : P → X)
    [Finite (ConnectedComponents (robustLocus f))]
    (hdense : closure (f '' robustLocus f) = closure (Set.range f)) :
    (⋃ c : ConnectedComponents (robustLocus f), closure (f '' componentSet f c)) =
      closure (Set.range f) := by
  have h1 : (⋃ c : ConnectedComponents (robustLocus f), closure (f '' componentSet f c)) =
      closure (⋃ c : ConnectedComponents (robustLocus f), f '' componentSet f c) :=
    (closure_iUnion_of_finite (fun c => f '' componentSet f c)).symm
  rw [h1, ← Set.image_iUnion, iUnion_componentSet f, hdense]

end Components

section Theorem1MaximalStrategies

variable {P X : Type*} [TopologicalSpace P] [PseudoMetricSpace X]

/-- Theorem 1 (maximal strategies): let `f : P → X` be continuous into a pseudometric space `X`,
and suppose `R_f` has nonempty connected components with `f(R_f)` dense in `L`.
For any nonempty family `A : ι → Set P` of nonempty strategies whose closures lie in component
closures (in particular, any family of connected subsets of `R_f`, even with infinitely many
members), every finite-menu error `W_j` for `A` is at least that for the components of `R_f`.
If `⋃ h, f '' A h` is still dense in `L`, then `W_∞` is unchanged and `W_j - W_∞` (in
particular `Γ`) for `A` is at least that for the components. Both bounds are attained by the
components themselves. -/
theorem theorem1_maximal_strategies (f : P → X)
    (hf : Continuous f) {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    [Nonempty (ConnectedComponents (robustLocus f))]
    (hdense : closure (f '' robustLocus f) = closure (Set.range f))
    {ι : Type*} [Nonempty ι] (A : ι → Set P) (hA_ne : ∀ h, (A h).Nonempty)
    (hA_conf : ∀ h, ∃ c : ConnectedComponents (robustLocus f), A h ⊆ closure (componentSet f c)) :
    (∀ j ≥ 1,
      W (fun c => f '' componentSet f c) K j ≤ W (fun h => f '' A h) K j) ∧
    (closure (⋃ h, f '' A h) = closure (Set.range f) →
      W_inf (fun h => f '' A h) K = W_inf (fun c => f '' componentSet f c) K ∧
      ∀ j ≥ 1,
        W (fun c => f '' componentSet f c) K j - W_inf (fun c => f '' componentSet f c) K ≤
        W (fun h => f '' A h) K j - W_inf (fun h => f '' A h) K) := by
  have hdom : ∀ h : ι, ∃ c : ConnectedComponents (robustLocus f),
      closedAttainable (fun h => f '' A h) h ⊆ closedAttainable (fun c => f '' componentSet f c) c := by
    intro h
    obtain ⟨c, hsub⟩ := hA_conf h
    refine ⟨c, ?_⟩
    unfold closedAttainable
    apply closure_minimal _ isClosed_closure
    calc f '' A h ⊆ f '' closure (componentSet f c) := Set.image_mono hsub
      _ ⊆ closure (f '' componentSet f c) := image_closure_subset_closure_image hf
  have hW_le : ∀ j ≥ 1, W (fun c => f '' componentSet f c) K j ≤ W (fun h => f '' A h) K j := by
    intro j hj
    exact W_le_of_domination (fun h => f '' A h) (fun c => f '' componentSet f c)
      hK hKne (fun h => (hA_ne h).image f) hdom hj
  refine ⟨hW_le, fun hAdense => ?_⟩
  have hL_comp : globalClosure (fun c => f '' componentSet f c) = closure (Set.range f) := by
    unfold globalClosure
    rw [← Set.image_iUnion, iUnion_componentSet f, hdense]
  have hL_A : globalClosure (fun h => f '' A h) = closure (Set.range f) := hAdense
  have hWinf_eq : W_inf (fun h => f '' A h) K = W_inf (fun c => f '' componentSet f c) K := by
    unfold W_inf
    rw [hL_A, hL_comp]
  refine ⟨hWinf_eq, fun j hj => ?_⟩
  linarith [hW_le j hj]

end Theorem1MaximalStrategies

end StructureCompetition
