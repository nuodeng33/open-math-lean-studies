module

public import StructureCompetition.StableCore.Glaeser
public import StructureCompetition.NormRobustness
public import Mathlib.Topology.LocallyClosed
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Theorem 1 (Simultaneous Minimum) and Presentation Equivalences (§1 of `STABLE-CORE.md`)

Formalizes:
- Menu errors `W_R`, `W_M`, `W_inf_R`, `W_inf_M`.
- Unconditional lower bound: for ANY continuous surjection `q : Q → P`,
  `q '' stableCore (f ∘ q) ⊆ stableCore f`, every component of `R_{f ∘ q}` or `M_{f ∘ q}`
  maps into a unique component of `M_f`, and `W_M f K j ≤ W_R (f ∘ q) K j`,
  `W_M f K j ≤ W_M (f ∘ q) K j`.
- Universal realizing presentation `Q = (P × {0}) ∪ (M × (0, 1])` with `q(p, t) = p`:
  continuous, surjective, connected fibers, continuous zero section, and simultaneously
  attaining `W_R (f ∘ q) K j = W_M (f ∘ q) K j = W_M f K j` for every `j ≥ 1`, every
  compact nonempty `K`, and every pseudometric/norm.
- **Theorem 1 (simultaneous minimum)** and strict-advantage survival characterization.
- Proper realizing presentation when `M` is locally closed in `P`.
- Commutation of Glaeser refinement with open surjections, preservation of `W_M` under
  connected-fiber open surjections, and the `M = R_f` identity case.
- The two §1 counterexamples: trivial coarsening `P = L` and the proper connected-fiber
  monotone surjection `q(t) = sgn(t) max(|t| - 1, 0)` on `ℝ`.
-/

@[expose] public section

namespace StructureCompetition

universe u v

section MenuErrorDefs

variable {P X : Type*} [TopologicalSpace P] [PseudoMetricSpace X]

/-- Menu error using connected components of the robust locus `R_f`. -/
noncomputable def W_R (f : P → X) (K : Set X) (j : ℕ) : ℝ :=
  W (fun c => f '' componentSet f c) K j

/-- Menu error using connected components of the stable core `M_f`. -/
noncomputable def W_M (f : P → X) (K : Set X) (j : ℕ) : ℝ :=
  W (fun c => f '' stableComponentSet f c) K j

/-- Adaptive error using connected components of `R_f`. -/
noncomputable def W_inf_R (f : P → X) (K : Set X) : ℝ :=
  W_inf (fun c => f '' componentSet f c) K

/-- Adaptive error using connected components of `M_f`. -/
noncomputable def W_inf_M (f : P → X) (K : Set X) : ℝ :=
  W_inf (fun c => f '' stableComponentSet f c) K

/-- Target adaptive error `sup_{x ∈ K} dist(x, closure (range f))`. -/
noncomputable def W_inf_target (f : P → X) (K : Set X) : ℝ :=
  sSup ((fun x => Metric.infDist x (closure (Set.range f))) '' K)

lemma W_inf_R_eq_target (f : P → X) (K : Set X)
    (hdense : closure (f '' robustLocus f) = closure (Set.range f)) :
    W_inf_R f K = W_inf_target f K := by
  unfold W_inf_R W_inf W_inf_target globalClosure
  rw [← Set.image_iUnion, iUnion_componentSet, hdense]

lemma W_inf_M_eq_target (f : P → X) (K : Set X)
    (hdense : closure (f '' stableCore f) = closure (Set.range f)) :
    W_inf_M f K = W_inf_target f K := by
  unfold W_inf_M W_inf W_inf_target globalClosure
  rw [← Set.image_iUnion, iUnion_stableComponentSet, hdense]

omit [TopologicalSpace P] in
lemma W_inf_target_comp {Q : Type*} (f : P → X) {q : Q → P}
    (hq : Function.Surjective q) (K : Set X) :
    W_inf_target (f ∘ q) K = W_inf_target f K := by
  unfold W_inf_target
  rw [range_comp_of_surjective f hq]

end MenuErrorDefs

section LowerBound

variable {Q P X : Type*} [TopologicalSpace Q] [TopologicalSpace P] [TopologicalSpace X]

/-- Core lemma of Theorem 1 (lower bound): if `q : Q → P` is continuous and surjective,
and `f ∘ q` is open on `U ⊆ Q` into `L`, then `f` is open on `q '' U` into `L`. -/
theorem isOpenMap_image_of_comp_isOpenMap (f : P → X) {q : Q → P}
    (hq_cont : Continuous q) (hq_surj : Function.Surjective q)
    {U : Set Q} (hopen : IsOpenMap (restrictToTarget (f ∘ q) U)) :
    IsOpenMap (restrictToTarget f (q '' U)) := by
  rw [isOpenMap_restrictToTarget_iff_subset_glaeserStep] at hopen ⊢
  have hrange : closure (Set.range (f ∘ q)) = closure (Set.range f) := by
    rw [range_comp_of_surjective f hq_surj]
  rintro p ⟨u, huU, rfl⟩
  rw [mem_glaeserStep_iff]
  refine ⟨⟨u, huU, rfl⟩, fun V hV => ?_⟩
  have hu_step := hopen huU
  rw [mem_glaeserStep_iff] at hu_step
  have hpre : q ⁻¹' V ∈ nhds u := hq_cont.continuousAt hV
  have him := hu_step.2 (q ⁻¹' V) hpre
  rw [hrange] at him
  refine Filter.mem_of_superset him ?_
  rintro y ⟨w, ⟨hwV, hwU⟩, rfl⟩
  exact ⟨q w, ⟨hwV, ⟨w, hwU, rfl⟩⟩, rfl⟩

/-- Any open-restriction subset upstairs maps into `stableCore f`. -/
theorem image_subset_stableCore_of_comp_isOpenMap (f : P → X) {q : Q → P}
    (hq_cont : Continuous q) (hq_surj : Function.Surjective q)
    {U : Set Q} (hopen : IsOpenMap (restrictToTarget (f ∘ q) U)) :
    q '' U ⊆ stableCore f :=
  subset_stableCore_of_isOpenMap f (isOpenMap_image_of_comp_isOpenMap f hq_cont hq_surj hopen)

theorem image_stableCore_comp_subset (f : P → X) {q : Q → P}
    (hq_cont : Continuous q) (hq_surj : Function.Surjective q) :
    q '' stableCore (f ∘ q) ⊆ stableCore f :=
  image_subset_stableCore_of_comp_isOpenMap f hq_cont hq_surj
    (isOpenMap_restrictToTarget_stableCore (f ∘ q))

theorem image_robustLocus_comp_subset (f : P → X) {q : Q → P}
    (hq_cont : Continuous q) (hq_surj : Function.Surjective q) :
    q '' robustLocus (f ∘ q) ⊆ stableCore f :=
  image_subset_stableCore_of_comp_isOpenMap f hq_cont hq_surj
    (isOpenMap_restrictToTarget_robustLocus (f ∘ q))

/-- Every connected component of `stableCore (f ∘ q)` maps into a unique connected
component of `stableCore f`. -/
theorem stableComponent_maps_into (f : P → X) {q : Q → P}
    (hq_cont : Continuous q) (hq_surj : Function.Surjective q)
    (c' : ConnectedComponents (stableCore (f ∘ q))) :
    ∃! c : ConnectedComponents (stableCore f),
      q '' stableComponentSet (f ∘ q) c' ⊆ stableComponentSet f c := by
  apply connected_subset_stableCore_subset_component f
  · exact (isConnected_stableComponentSet (f ∘ q) c').image q hq_cont.continuousOn
  · exact (Set.image_mono (stableComponentSet_subset_stableCore (f ∘ q) c')).trans
      (image_stableCore_comp_subset f hq_cont hq_surj)

/-- Every connected component of `robustLocus (f ∘ q)` maps into a unique connected
component of `stableCore f`. -/
theorem robustComponent_maps_into_stableCore (f : P → X) {q : Q → P}
    (hq_cont : Continuous q) (hq_surj : Function.Surjective q)
    (c' : ConnectedComponents (robustLocus (f ∘ q))) :
    ∃! c : ConnectedComponents (stableCore f),
      q '' componentSet (f ∘ q) c' ⊆ stableComponentSet f c := by
  apply connected_subset_stableCore_subset_component f
  · exact (isConnected_componentSet (f ∘ q) c').image q hq_cont.continuousOn
  · exact (Set.image_mono (componentSet_subset_robustLocus (f ∘ q) c')).trans
      (image_robustLocus_comp_subset f hq_cont hq_surj)

/-- Lower bound for `W_R`: for ANY continuous surjection `q : Q → P`,
`W_M f K j ≤ W_R (f ∘ q) K j` for all `j ≥ 1`. -/
theorem W_M_le_W_R_comp {X : Type*} [PseudoMetricSpace X] (f : P → X) {q : Q → P}
    (hq_cont : Continuous q) (hq_surj : Function.Surjective q)
    {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    [Nonempty (ConnectedComponents (stableCore f))]
    [Nonempty (ConnectedComponents (robustLocus (f ∘ q)))]
    {j : ℕ} (hj : 1 ≤ j) :
    W_M f K j ≤ W_R (f ∘ q) K j := by
  apply W_le_of_domination
    (fun c' => (f ∘ q) '' componentSet (f ∘ q) c')
    (fun c => f '' stableComponentSet f c)
    hK hKne (fun c' => (componentSet_nonempty (f ∘ q) c').image _) _ hj
  intro c'
  obtain ⟨c, hc, -⟩ := robustComponent_maps_into_stableCore f hq_cont hq_surj c'
  refine ⟨c, closure_mono ?_⟩
  dsimp only
  rw [Set.image_comp f q]
  exact Set.image_mono hc

/-- Lower bound for `W_M`: for ANY continuous surjection `q : Q → P`,
`W_M f K j ≤ W_M (f ∘ q) K j` for all `j ≥ 1`. -/
theorem W_M_le_W_M_comp {X : Type*} [PseudoMetricSpace X] (f : P → X) {q : Q → P}
    (hq_cont : Continuous q) (hq_surj : Function.Surjective q)
    {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    [Nonempty (ConnectedComponents (stableCore f))]
    [Nonempty (ConnectedComponents (stableCore (f ∘ q)))]
    {j : ℕ} (hj : 1 ≤ j) :
    W_M f K j ≤ W_M (f ∘ q) K j := by
  apply W_le_of_domination
    (fun c' => (f ∘ q) '' stableComponentSet (f ∘ q) c')
    (fun c => f '' stableComponentSet f c)
    hK hKne (fun c' => (stableComponentSet_nonempty (f ∘ q) c').image _) _ hj
  intro c'
  obtain ⟨c, hc, -⟩ := stableComponent_maps_into f hq_cont hq_surj c'
  refine ⟨c, closure_mono ?_⟩
  dsimp only
  rw [Set.image_comp f q]
  exact Set.image_mono hc

end LowerBound

section UniversalPresentation

variable {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]

/-- The universal realizing presentation space `Q = (P × {0}) ∪ (M × (0, 1])` from
Theorem 1 of `STABLE-CORE.md`. -/
def universalSpace (f : P → X) : Set (P × ℝ) :=
  (Set.univ ×ˢ ({0} : Set ℝ)) ∪ (stableCore f ×ˢ Set.Ioc (0 : ℝ) 1)

/-- The canonical projection `q : Q → P`, `q(p, t) = p`. -/
def universalProj (f : P → X) (x : universalSpace f) : P :=
  x.1.1

/-- The canonical zero section `s : P → Q`, `s(p) = (p, 0)`. -/
def universalSection (f : P → X) (p : P) : universalSpace f :=
  ⟨(p, 0), Or.inl ⟨Set.mem_univ p, rfl⟩⟩

lemma continuous_universalProj (f : P → X) : Continuous (universalProj f) :=
  continuous_fst.comp continuous_subtypeVal

lemma continuous_universalSection (f : P → X) : Continuous (universalSection f) :=
  Continuous.subtype_mk (continuous_id.prodMk continuous_const) _

lemma universalProj_comp_section (f : P → X) :
    universalProj f ∘ universalSection f = id := rfl

lemma surjective_universalProj (f : P → X) : Function.Surjective (universalProj f) :=
  fun p => ⟨universalSection f p, rfl⟩

/-- Every fiber of `universalProj f` is connected (a singleton if `p ∉ M`, or homeomorphic
to `[0, 1]` if `p ∈ M`). -/
theorem isConnected_universalProj_fiber (f : P → X) (p : P) :
    IsConnected (universalProj f ⁻¹' {p}) := by
  by_cases hp : p ∈ stableCore f
  · let emb : Set.Icc (0 : ℝ) 1 → universalSpace f := fun t =>
      ⟨(p, t.1), by
        rcases eq_or_lt_of_le t.2.1 with h0 | hpos
        · exact Or.inl ⟨Set.mem_univ p, h0.symm⟩
        · exact Or.inr ⟨hp, hpos, t.2.2⟩⟩
    have hEq : (universalProj f ⁻¹' {p} : Set (universalSpace f)) = emb '' Set.univ := by
      ext ⟨⟨p', t⟩, hx⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, universalProj, Set.mem_image,
        Set.mem_univ, true_and, emb, Subtype.mk.injEq, Prod.mk.injEq]
      constructor
      · rintro rfl
        have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
          rcases hx with ⟨-, h0⟩ | ⟨-, hpos, hle⟩
          · have ht0 : t = 0 := h0
            rw [ht0]
            exact ⟨le_rfl, zero_le_one⟩
          · exact ⟨hpos.le, hle⟩
        exact ⟨⟨t, ht⟩, rfl, rfl⟩
      · rintro ⟨⟨t', -⟩, rfl, rfl⟩
        rfl
    rw [hEq]
    have hcont : Continuous emb :=
      Continuous.subtype_mk (continuous_const.prodMk continuous_subtypeVal) _
    have : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
      Subtype.connectedSpace (isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1))
    exact isConnected_univ.image emb hcont.continuousOn
  · have hEq : (universalProj f ⁻¹' {p} : Set (universalSpace f)) = {universalSection f p} := by
      ext ⟨⟨p', t⟩, hx⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, universalProj, universalSection]
      constructor
      · rintro rfl
        apply Subtype.ext
        change (p', t) = (p', 0)
        rcases hx with ⟨-, h0⟩ | ⟨hp', -⟩
        · have ht0 : t = 0 := h0; rw [ht0]
        · exact absurd hp' hp
      · intro h
        exact congrArg (fun z : universalSpace f => z.1.1) h
    rw [hEq]
    exact isConnected_singleton

/-- The positive-height locus `{(p, t) ∈ Q | t > 0}` is open in `Q`. -/
def posHeightSet (f : P → X) : Set (universalSpace f) :=
  { x | 0 < x.1.2 }

lemma isOpen_posHeightSet (f : P → X) : IsOpen (posHeightSet f) :=
  isOpen_lt continuous_const (continuous_snd.comp continuous_subtypeVal)

/-- Every point of the positive-height locus lies in `robustLocus (f ∘ universalProj f)`. -/
theorem posHeightSet_subset_robustLocus (f : P → X) :
    posHeightSet f ⊆ robustLocus (f ∘ universalProj f) := by
  have hrange : closure (Set.range (f ∘ universalProj f)) = closure (Set.range f) := by
    rw [range_comp_of_surjective f (surjective_universalProj f)]
  apply interior_maximal _ (isOpen_posHeightSet f)
  rintro ⟨⟨p, t⟩, hx⟩ ht
  have ht_pos : 0 < t := ht
  have hpM : p ∈ stableCore f := by
    rcases hx with ⟨-, h0⟩ | ⟨hpM, -⟩
    · have ht0 : t = 0 := h0; linarith
    · exact hpM
  have ht_le : t ≤ 1 := by
    rcases hx with ⟨-, h0⟩ | ⟨-, -, hle⟩
    · have ht0 : t = 0 := h0; linarith
    · exact hle
  intro U hU
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at hU
  obtain ⟨W, hW_nhds, hW_sub⟩ := hU
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hW_nhds
  obtain ⟨A, hA_nhds, B, hB_nhds, hAB⟩ := hW_nhds
  have hp_step : p ∈ glaeserStep f (stableCore f) := by
    rw [glaeserStep_stableCore]
    exact hpM
  rw [mem_glaeserStep_iff] at hp_step
  have hnbhd : f '' (A ∩ stableCore f) ∈ nhdsWithin (f p) (closure (Set.range f)) :=
    hp_step.2 A hA_nhds
  rw [hrange]
  refine Filter.mem_of_superset hnbhd ?_
  rintro y ⟨p', ⟨hp'A, hp'M⟩, rfl⟩
  have hx' : (p', t) ∈ universalSpace f := Or.inr ⟨hp'M, ht, ht_le⟩
  have hmemU : (⟨(p', t), hx'⟩ : universalSpace f) ∈ U :=
    hW_sub (hAB ⟨hp'A, mem_of_mem_nhds hB_nhds⟩)
  exact ⟨⟨(p', t), hx'⟩, hmemU, rfl⟩

/-- Helper: the positive-height lift `C × (0, 1]` of a component `c` of `stableCore f`
is connected and lies in `posHeightSet f`. -/
lemma isConnected_posHeightLift (f : P → X) (c : ConnectedComponents (stableCore f)) :
    IsConnected ({ x : universalSpace f | x.1.1 ∈ stableComponentSet f c ∧ 0 < x.1.2 }) := by
  let Lc : Set (universalSpace f) := { x | x.1.1 ∈ stableComponentSet f c ∧ 0 < x.1.2 }
  have hprod : IsConnected (stableComponentSet f c ×ˢ Set.Ioc (0 : ℝ) 1) :=
    (isConnected_stableComponentSet f c).prod (isConnected_Ioc (zero_lt_one : (0 : ℝ) < 1))
  have hsub : stableComponentSet f c ×ˢ Set.Ioc (0 : ℝ) 1 ⊆ universalSpace f := by
    rintro ⟨p, t⟩ ⟨hp, ht⟩
    exact Or.inr ⟨stableComponentSet_subset_stableCore f c hp, ht⟩
  have him : Subtype.val '' Lc = stableComponentSet f c ×ˢ Set.Ioc (0 : ℝ) 1 := by
    ext ⟨p, t⟩
    constructor
    · rintro ⟨⟨⟨p', t'⟩, hx⟩, ⟨hp', ht'⟩, hEq⟩
      cases hEq
      have ht_pos : 0 < t := ht'
      refine ⟨hp', ht_pos, ?_⟩
      rcases hx with ⟨-, h0⟩ | ⟨-, -, hle⟩
      · have ht0 : t = 0 := h0; linarith
      · exact hle
    · rintro ⟨hp, ht⟩
      exact ⟨⟨(p, t), hsub ⟨hp, ht⟩⟩, ⟨hp, ht.1⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hp⟩ := stableComponentSet_nonempty f c
    exact ⟨⟨(p, 1), hsub ⟨hp, zero_lt_one, le_rfl⟩⟩, hp, zero_lt_one⟩
  · exact (Topology.IsInducing.subtypeVal.isPreconnected_image (s := Lc)).mp
      (him.symm ▸ hprod.isPreconnected)

/-- For every connected component `c` of `stableCore f`, its positive-height lift
lies in a component `c'` of `robustLocus (f ∘ universalProj f)` whose closed output
equals `closure (f '' C)`. -/
theorem universal_component_lift_robust (f : P → X)
    (c : ConnectedComponents (stableCore f)) :
    ∃ c' : ConnectedComponents (robustLocus (f ∘ universalProj f)),
      closure ((f ∘ universalProj f) '' componentSet (f ∘ universalProj f) c') =
        closure (f '' stableComponentSet f c) := by
  let Lc : Set (universalSpace f) := { x | x.1.1 ∈ stableComponentSet f c ∧ 0 < x.1.2 }
  have hLc_sub_R : Lc ⊆ robustLocus (f ∘ universalProj f) :=
    Set.Subset.trans (fun _ hx => hx.2) (posHeightSet_subset_robustLocus f)
  obtain ⟨c', hc'⟩ := connected_subset_robustLocus_subset_component
    (f ∘ universalProj f) (isConnected_posHeightLift f c) hLc_sub_R
  refine ⟨c', ?_⟩
  have hdom_up : stableComponentSet f c ⊆
      universalProj f '' componentSet (f ∘ universalProj f) c' := by
    intro p hp
    have hx : (p, (1 : ℝ)) ∈ universalSpace f :=
      Or.inr ⟨stableComponentSet_subset_stableCore f c hp, zero_lt_one, le_rfl⟩
    exact ⟨⟨(p, 1), hx⟩, hc' ⟨hp, zero_lt_one⟩, rfl⟩
  obtain ⟨c₂, hc₂, -⟩ := robustComponent_maps_into_stableCore f
    (continuous_universalProj f) (surjective_universalProj f) c'
  have hceq : c₂ = c := by
    by_contra hne
    obtain ⟨p, hp⟩ := stableComponentSet_nonempty f c
    exact Set.disjoint_left.mp (stableComponentSet_disjoint_of_ne f hne)
      (hc₂ (hdom_up hp)) hp
  rw [hceq] at hc₂
  have heq_img : universalProj f '' componentSet (f ∘ universalProj f) c' =
      stableComponentSet f c :=
    Set.Subset.antisymm hc₂ hdom_up
  rw [Set.image_comp f (universalProj f), heq_img]

/-- Analogous component lift for `stableCore (f ∘ universalProj f)`. -/
theorem universal_component_lift_stable (f : P → X)
    (c : ConnectedComponents (stableCore f)) :
    ∃ c' : ConnectedComponents (stableCore (f ∘ universalProj f)),
      closure ((f ∘ universalProj f) '' stableComponentSet (f ∘ universalProj f) c') =
        closure (f '' stableComponentSet f c) := by
  let Lc : Set (universalSpace f) := { x | x.1.1 ∈ stableComponentSet f c ∧ 0 < x.1.2 }
  have hLc_sub_M : Lc ⊆ stableCore (f ∘ universalProj f) :=
    Set.Subset.trans (Set.Subset.trans (fun _ hx => hx.2) (posHeightSet_subset_robustLocus f))
      (robustLocus_subset_stableCore (f ∘ universalProj f))
  obtain ⟨c', hc', -⟩ := connected_subset_stableCore_subset_component
    (f ∘ universalProj f) (isConnected_posHeightLift f c) hLc_sub_M
  refine ⟨c', ?_⟩
  have hdom_up : stableComponentSet f c ⊆
      universalProj f '' stableComponentSet (f ∘ universalProj f) c' := by
    intro p hp
    have hx : (p, (1 : ℝ)) ∈ universalSpace f :=
      Or.inr ⟨stableComponentSet_subset_stableCore f c hp, zero_lt_one, le_rfl⟩
    exact ⟨⟨(p, 1), hx⟩, hc' ⟨hp, zero_lt_one⟩, rfl⟩
  obtain ⟨c₂, hc₂, -⟩ := stableComponent_maps_into f
    (continuous_universalProj f) (surjective_universalProj f) c'
  have hceq : c₂ = c := by
    by_contra hne
    obtain ⟨p, hp⟩ := stableComponentSet_nonempty f c
    exact Set.disjoint_left.mp (stableComponentSet_disjoint_of_ne f hne)
      (hc₂ (hdom_up hp)) hp
  rw [hceq] at hc₂
  have heq_img : universalProj f '' stableComponentSet (f ∘ universalProj f) c' =
      stableComponentSet f c :=
    Set.Subset.antisymm hc₂ hdom_up
  rw [Set.image_comp f (universalProj f), heq_img]

lemma nonempty_robust_universal_of_nonempty_stableCore (f : P → X)
    [hM : Nonempty (ConnectedComponents (stableCore f))] :
    Nonempty (ConnectedComponents (robustLocus (f ∘ universalProj f))) := by
  obtain ⟨c⟩ := hM
  obtain ⟨c', -⟩ := universal_component_lift_robust f c
  exact ⟨c'⟩

lemma nonempty_stable_universal_of_nonempty_stableCore (f : P → X)
    [hM : Nonempty (ConnectedComponents (stableCore f))] :
    Nonempty (ConnectedComponents (stableCore (f ∘ universalProj f))) := by
  obtain ⟨c⟩ := hM
  obtain ⟨c', -⟩ := universal_component_lift_stable f c
  exact ⟨c'⟩

/-- Image of `robustLocus (f ∘ universalProj f)` equals `f '' stableCore f`. -/
lemma image_robustLocus_universal (f : P → X) :
    (f ∘ universalProj f) '' robustLocus (f ∘ universalProj f) = f '' stableCore f := by
  apply Set.Subset.antisymm
  · rw [Set.image_comp f (universalProj f)]
    exact Set.image_mono (image_robustLocus_comp_subset f
      (continuous_universalProj f) (surjective_universalProj f))
  · rintro y ⟨p, hpM, rfl⟩
    have hx : (p, (1 : ℝ)) ∈ universalSpace f := Or.inr ⟨hpM, zero_lt_one, le_rfl⟩
    have hpos : (⟨(p, 1), hx⟩ : universalSpace f) ∈ posHeightSet f := by
      show (0 : ℝ) < 1; exact zero_lt_one
    exact ⟨⟨(p, 1), hx⟩, posHeightSet_subset_robustLocus f hpos, rfl⟩

/-- Image of `stableCore (f ∘ universalProj f)` equals `f '' stableCore f`. -/
lemma image_stableCore_universal (f : P → X) :
    (f ∘ universalProj f) '' stableCore (f ∘ universalProj f) = f '' stableCore f := by
  apply Set.Subset.antisymm
  · rw [Set.image_comp f (universalProj f)]
    exact Set.image_mono (image_stableCore_comp_subset f
      (continuous_universalProj f) (surjective_universalProj f))
  · rw [← image_robustLocus_universal f]
    exact Set.image_mono (robustLocus_subset_stableCore (f ∘ universalProj f))

/-- Universal attainment of `W_R`, `W_M`, and `W_inf`. -/
theorem universal_attains {X : Type*} [PseudoMetricSpace X] (f : P → X)
    {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    [Nonempty (ConnectedComponents (stableCore f))] :
    (∀ j ≥ 1, W_R (f ∘ universalProj f) K j = W_M f K j) ∧
    (∀ j ≥ 1, W_M (f ∘ universalProj f) K j = W_M f K j) ∧
    W_inf_R (f ∘ universalProj f) K = W_inf_M f K ∧
    W_inf_M (f ∘ universalProj f) K = W_inf_M f K := by
  have : Nonempty (ConnectedComponents (robustLocus (f ∘ universalProj f))) :=
    nonempty_robust_universal_of_nonempty_stableCore f
  have : Nonempty (ConnectedComponents (stableCore (f ∘ universalProj f))) :=
    nonempty_stable_universal_of_nonempty_stableCore f
  refine ⟨fun j hj => ?_, fun j hj => ?_, ?_, ?_⟩
  · apply le_antisymm
    · apply W_le_of_domination
        (fun c => f '' stableComponentSet f c)
        (fun c' => (f ∘ universalProj f) '' componentSet (f ∘ universalProj f) c')
        hK hKne (fun c => (stableComponentSet_nonempty f c).image _) _ hj
      intro c
      obtain ⟨c', hc'⟩ := universal_component_lift_robust f c
      exact ⟨c', hc'.symm.subset⟩
    · exact W_M_le_W_R_comp f (continuous_universalProj f) (surjective_universalProj f)
        hK hKne hj
  · apply le_antisymm
    · apply W_le_of_domination
        (fun c => f '' stableComponentSet f c)
        (fun c' => (f ∘ universalProj f) '' stableComponentSet (f ∘ universalProj f) c')
        hK hKne (fun c => (stableComponentSet_nonempty f c).image _) _ hj
      intro c
      obtain ⟨c', hc'⟩ := universal_component_lift_stable f c
      exact ⟨c', hc'.symm.subset⟩
    · exact W_M_le_W_M_comp f (continuous_universalProj f) (surjective_universalProj f)
        hK hKne hj
  · unfold W_inf_R W_inf_M W_inf globalClosure
    rw [← Set.image_iUnion, iUnion_componentSet, ← Set.image_iUnion, iUnion_stableComponentSet,
      image_robustLocus_universal f]
  · unfold W_inf_M W_inf globalClosure
    rw [← Set.image_iUnion, iUnion_stableComponentSet, ← Set.image_iUnion, iUnion_stableComponentSet,
      image_stableCore_universal f]

/-- **Theorem 1 (Simultaneous Minimum, `STABLE-CORE.md` §1)**:
For every `j ≥ 1`, every compact nonempty `K ⊆ X`, and every pseudometric on `X`:
1. Lower bound: for EVERY continuous surjection `q : Q → P` (with nonempty robust/stable locus),
   `W_M f K j ≤ W_R (f ∘ q) K j` and `W_M f K j ≤ W_M (f ∘ q) K j`.
2. Simultaneous attainment: the single presentation `(universalSpace f, universalProj f)`
   (independent of `j`, `K`, and the metric/norm!) is continuous, surjective, has connected
   fibers and a continuous zero section, and attains both minima simultaneously:
   `W_R (f ∘ q) K j = W_M (f ∘ q) K j = W_M f K j` and preserves `W_inf`. -/
theorem theorem1_simultaneous_minimum {P : Type u} {X : Type v}
    [TopologicalSpace P] [PseudoMetricSpace X] (f : P → X)
    [Nonempty (ConnectedComponents (stableCore f))] :
    (∀ (Q : Type u) [TopologicalSpace Q] (q : Q → P),
      Continuous q → Function.Surjective q →
      ∀ [Nonempty (ConnectedComponents (robustLocus (f ∘ q)))],
      ∀ {K : Set X}, IsCompact K → K.Nonempty → ∀ j ≥ 1,
        W_M f K j ≤ W_R (f ∘ q) K j) ∧
    (∀ (Q : Type u) [TopologicalSpace Q] (q : Q → P),
      Continuous q → Function.Surjective q →
      ∀ [Nonempty (ConnectedComponents (stableCore (f ∘ q)))],
      ∀ {K : Set X}, IsCompact K → K.Nonempty → ∀ j ≥ 1,
        W_M f K j ≤ W_M (f ∘ q) K j) ∧
    (Continuous (universalProj f) ∧
      Function.Surjective (universalProj f) ∧
      (∀ p : P, IsConnected (universalProj f ⁻¹' {p})) ∧
      (Continuous (universalSection f) ∧ universalProj f ∘ universalSection f = id) ∧
      ∀ {K : Set X}, IsCompact K → K.Nonempty →
        (∀ j ≥ 1, W_R (f ∘ universalProj f) K j = W_M f K j) ∧
        (∀ j ≥ 1, W_M (f ∘ universalProj f) K j = W_M f K j) ∧
        W_inf_R (f ∘ universalProj f) K = W_inf_M f K ∧
        W_inf_M (f ∘ universalProj f) K = W_inf_M f K) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Q _ q hcont hsurj _ K hK hKne j hj
    exact W_M_le_W_R_comp f hcont hsurj hK hKne hj
  · intro Q _ q hcont hsurj _ K hK hKne j hj
    exact W_M_le_W_M_comp f hcont hsurj hK hKne hj
  · refine ⟨continuous_universalProj f, surjective_universalProj f,
      isConnected_universalProj_fiber f,
      ⟨continuous_universalSection f, universalProj_comp_section f⟩, ?_⟩
    intro K hK hKne
    exact universal_attains f hK hKne

/-- Corollary of Theorem 1 (strict advantage survival):
strict advantage `W_inf_M f K < W_R (f ∘ q) K j` survives EVERY continuous surjection
`q : Q → P` (with nonempty robust locus) if and only if `W_inf_M f K < W_M f K j`. -/
theorem theorem1_strict_advantage_iff {P : Type u} {X : Type v}
    [TopologicalSpace P] [PseudoMetricSpace X] (f : P → X)
    {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty) {j : ℕ} (hj : 1 ≤ j)
    [Nonempty (ConnectedComponents (stableCore f))] :
    (∀ (Q : Type u) [TopologicalSpace Q] (q : Q → P),
      Continuous q → Function.Surjective q →
      ∀ [Nonempty (ConnectedComponents (robustLocus (f ∘ q)))],
      W_inf_M f K < W_R (f ∘ q) K j) ↔
    W_inf_M f K < W_M f K j := by
  constructor
  · intro hall
    have : Nonempty (ConnectedComponents (robustLocus (f ∘ universalProj f))) :=
      nonempty_robust_universal_of_nonempty_stableCore f
    have hspec := hall (universalSpace f) (universalProj f)
      (continuous_universalProj f) (surjective_universalProj f)
    have hatt := (universal_attains f hK hKne).1 j hj
    rwa [hatt] at hspec
  · intro hlt Q _ q hcont hsurj _
    exact lt_of_lt_of_le hlt (W_M_le_W_R_comp f hcont hsurj hK hKne hj)

end UniversalPresentation

section ProperLocallyClosed

variable {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]

/-- When `M = stableCore f` is locally closed in `P`, replacing `M` by `closure M` in
the universal space gives a closed subset of `P × [0, 1]`, hence a PROPER realizing
presentation (`STABLE-CORE.md`, §1). -/
def properUniversalSpace (f : P → X) : Set (P × Set.Icc (0 : ℝ) 1) :=
  { x | x.2.1 = 0 ∨ x.1 ∈ closure (stableCore f) }

def properUniversalProj (f : P → X) (x : properUniversalSpace f) : P :=
  x.1.1

def properUniversalSection (f : P → X) (p : P) : properUniversalSpace f :=
  ⟨(p, ⟨0, le_rfl, zero_le_one⟩), Or.inl rfl⟩

lemma isClosed_properUniversalSpace (f : P → X) : IsClosed (properUniversalSpace f) := by
  have h1 : IsClosed ({ x : P × Set.Icc (0 : ℝ) 1 | x.2.1 = 0 }) :=
    isClosed_eq (continuous_subtypeVal.comp continuous_snd) continuous_const
  have h2 : IsClosed ({ x : P × Set.Icc (0 : ℝ) 1 | x.1 ∈ closure (stableCore f) }) :=
    isClosed_closure.preimage continuous_fst
  exact h1.union h2

lemma continuous_properUniversalProj (f : P → X) : Continuous (properUniversalProj f) :=
  continuous_fst.comp continuous_subtypeVal

lemma surjective_properUniversalProj (f : P → X) : Function.Surjective (properUniversalProj f) :=
  fun p => ⟨properUniversalSection f p, rfl⟩

/-- `properUniversalProj f` is a proper map (no local closedness hypothesis needed for
properness itself). -/
theorem isProperMap_properUniversalProj (f : P → X) :
    IsProperMap (properUniversalProj f) := by
  have hfst : IsProperMap (Prod.fst : P × Set.Icc (0 : ℝ) 1 → P) :=
    isProperMap_fst_of_compactSpace
  have hsub : IsProperMap (Subtype.val : properUniversalSpace f → P × Set.Icc (0 : ℝ) 1) :=
    (isClosed_properUniversalSpace f).isClosedEmbedding_subtypeVal.isProperMap
  exact hfst.comp hsub

/-- When `stableCore f` is locally closed in `P`, `M × (0, 1]` is open in
`properUniversalSpace f` and lies in `robustLocus (f ∘ properUniversalProj f)`. -/
theorem properUniversal_attains_of_isLocallyClosed {X : Type*} [PseudoMetricSpace X] (f : P → X)
    (hlc : IsLocallyClosed (stableCore f))
    {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    [Nonempty (ConnectedComponents (stableCore f))] :
    ∃ (_ : Nonempty (ConnectedComponents (robustLocus (f ∘ properUniversalProj f)))),
      (∀ j ≥ 1, W_R (f ∘ properUniversalProj f) K j = W_M f K j) := by
  obtain ⟨U_open, V_closed, hU_open, hV_closed, hM_eq0⟩ := hlc
  have hM_eq : stableCore f = U_open ∩ closure (stableCore f) := by
    apply Set.Subset.antisymm
    · intro p hp
      exact ⟨(hM_eq0 ▸ hp).1, subset_closure hp⟩
    · rintro p ⟨hpU, hpcl⟩
      have hsubV : closure (stableCore f) ⊆ V_closed :=
        closure_minimal (hM_eq0.subset.trans Set.inter_subset_right) hV_closed
      exact hM_eq0.symm ▸ ⟨hpU, hsubV hpcl⟩
  let posM : Set (properUniversalSpace f) := { x | x.1.1 ∈ stableCore f ∧ 0 < x.1.2.1 }
  have hposM_open : IsOpen posM := by
    have hEq : posM =
        { x : properUniversalSpace f | x.1.1 ∈ U_open ∧ 0 < x.1.2.1 } := by
      ext ⟨⟨p, t⟩, hx⟩
      simp only [posM, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hpM, ht⟩
        rw [hM_eq] at hpM
        exact ⟨hpM.1, ht⟩
      · rintro ⟨hpU, ht⟩
        have hp_cl : p ∈ closure (stableCore f) := by
          rcases hx with h0 | hcl
          · exact absurd (h0 ▸ ht) (lt_irrefl 0)
          · exact hcl
        exact ⟨hM_eq.symm ▸ ⟨hpU, hp_cl⟩, ht⟩
    rw [hEq]
    exact (hU_open.preimage (continuous_fst.comp continuous_subtypeVal)).inter
      (isOpen_lt continuous_const (continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal)))
  have hrange : closure (Set.range (f ∘ properUniversalProj f)) = closure (Set.range f) := by
    rw [range_comp_of_surjective f (surjective_properUniversalProj f)]
  have hposM_sub_R : posM ⊆ robustLocus (f ∘ properUniversalProj f) := by
    apply interior_maximal _ hposM_open
    rintro ⟨⟨p, t⟩, hx⟩ ⟨hpM, ht⟩ U hU
    rw [nhds_subtype_eq_comap, Filter.mem_comap] at hU
    obtain ⟨W, hW_nhds, hW_sub⟩ := hU
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hW_nhds
    obtain ⟨A, hA_nhds, B, hB_nhds, hAB⟩ := hW_nhds
    have hp_step : p ∈ glaeserStep f (stableCore f) := by
      rw [glaeserStep_stableCore]; exact hpM
    rw [mem_glaeserStep_iff] at hp_step
    have hnbhd := hp_step.2 A hA_nhds
    rw [hrange]
    refine Filter.mem_of_superset hnbhd ?_
    rintro y ⟨p', ⟨hp'A, hp'M⟩, rfl⟩
    have hx' : (p', t) ∈ properUniversalSpace f := Or.inr (subset_closure hp'M)
    have hmemU : (⟨(p', t), hx'⟩ : properUniversalSpace f) ∈ U :=
      hW_sub (hAB ⟨hp'A, mem_of_mem_nhds hB_nhds⟩)
    exact ⟨⟨(p', t), hx'⟩, hmemU, rfl⟩
  have hlift : ∀ c : ConnectedComponents (stableCore f),
      ∃ c' : ConnectedComponents (robustLocus (f ∘ properUniversalProj f)),
        closure ((f ∘ properUniversalProj f) '' componentSet (f ∘ properUniversalProj f) c') =
          closure (f '' stableComponentSet f c) := by
    intro c
    let Lc : Set (properUniversalSpace f) :=
      { x | x.1.1 ∈ stableComponentSet f c ∧ 0 < x.1.2.1 }
    have hLc_sub_pos : Lc ⊆ posM :=
      fun x hx => ⟨stableComponentSet_subset_stableCore f c hx.1, hx.2⟩
    have hLc_sub_R : Lc ⊆ robustLocus (f ∘ properUniversalProj f) :=
      hLc_sub_pos.trans hposM_sub_R
    have hLc_conn : IsConnected Lc := by
      let emb : (stableComponentSet f c) × (Set.Ioc (0 : ℝ) 1) → properUniversalSpace f :=
        fun z => ⟨(z.1.1, ⟨z.2.1, z.2.2.1.le, z.2.2.2⟩),
          Or.inr (subset_closure (stableComponentSet_subset_stableCore f c z.1.2))⟩
      have hcont : Continuous emb :=
        Continuous.subtype_mk
          ((continuous_subtypeVal.comp continuous_fst).prodMk
            (Continuous.subtype_mk (continuous_subtypeVal.comp continuous_snd) _)) _
      have him : emb '' Set.univ = Lc := by
        ext ⟨⟨p, ⟨t, ht0, ht1⟩⟩, hx⟩
        simp only [Set.mem_image, Set.mem_univ, true_and, emb, Lc, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨⟨p', hp'⟩, ⟨t', ht'0, ht'1⟩⟩, hEq⟩
          have hp_eq : p' = p := congrArg (fun z : properUniversalSpace f => z.1.1) hEq
          have ht_eq : t' = t := congrArg (fun z : properUniversalSpace f => z.1.2.1) hEq
          subst hp_eq; subst ht_eq
          exact ⟨hp', ht'0⟩
        · rintro ⟨hp, ht⟩
          exact ⟨⟨⟨p, hp⟩, ⟨t, ht, ht1⟩⟩, rfl⟩
      rw [← him]
      have : ConnectedSpace (stableComponentSet f c) :=
        Subtype.connectedSpace (isConnected_stableComponentSet f c)
      have : ConnectedSpace (Set.Ioc (0 : ℝ) 1) :=
        Subtype.connectedSpace (isConnected_Ioc (zero_lt_one : (0 : ℝ) < 1))
      exact isConnected_univ.image emb hcont.continuousOn
    obtain ⟨c', hc'⟩ := connected_subset_robustLocus_subset_component
      (f ∘ properUniversalProj f) hLc_conn hLc_sub_R
    refine ⟨c', ?_⟩
    have hdom : stableComponentSet f c ⊆
        properUniversalProj f '' componentSet (f ∘ properUniversalProj f) c' := by
      intro p hp
      have hx : (p, (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1)) ∈ properUniversalSpace f :=
        Or.inr (subset_closure (stableComponentSet_subset_stableCore f c hp))
      exact ⟨⟨(p, ⟨1, zero_le_one, le_rfl⟩), hx⟩, hc' ⟨hp, zero_lt_one⟩, rfl⟩
    obtain ⟨c₂, hc₂, -⟩ := robustComponent_maps_into_stableCore f
      (continuous_properUniversalProj f) (surjective_properUniversalProj f) c'
    have hceq : c₂ = c := by
      by_contra hne
      obtain ⟨p, hp⟩ := stableComponentSet_nonempty f c
      exact Set.disjoint_left.mp (stableComponentSet_disjoint_of_ne f hne) (hc₂ (hdom hp)) hp
    rw [hceq] at hc₂
    rw [Set.image_comp f (properUniversalProj f), Set.Subset.antisymm hc₂ hdom]
  have hR : Nonempty (ConnectedComponents (robustLocus (f ∘ properUniversalProj f))) := by
    obtain ⟨c⟩ := ‹Nonempty (ConnectedComponents (stableCore f))›
    obtain ⟨c', -⟩ := hlift c
    exact ⟨c'⟩
  refine ⟨hR, fun j hj => le_antisymm ?_ ?_⟩
  · apply W_le_of_domination
      (fun c => f '' stableComponentSet f c)
      (fun c' => (f ∘ properUniversalProj f) '' componentSet (f ∘ properUniversalProj f) c')
      hK hKne (fun c => (stableComponentSet_nonempty f c).image _) _ hj
    intro c
    obtain ⟨c', hc'⟩ := hlift c
    exact ⟨c', hc'.symm.subset⟩
  · exact W_M_le_W_R_comp f (continuous_properUniversalProj f)
      (surjective_properUniversalProj f) hK hKne hj

end ProperLocallyClosed

section OpenSurjectionCommutation

variable {Q P X : Type*} [TopologicalSpace Q] [TopologicalSpace P] [TopologicalSpace X]

/-- If `M = R_f`, then the identity already attains the minimum: `W_R f K j = W_M f K j`. -/
theorem W_M_eq_W_R_of_stableCore_eq_robustLocus {X : Type*} [PseudoMetricSpace X] (f : P → X)
    (heq : stableCore f = robustLocus f)
    {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    [Nonempty (ConnectedComponents (stableCore f))]
    [Nonempty (ConnectedComponents (robustLocus f))]
    {j : ℕ} (hj : 1 ≤ j) :
    W_R f K j = W_M f K j := by
  apply le_antisymm
  · apply W_le_of_domination
      (fun c => f '' stableComponentSet f c)
      (fun c' => f '' componentSet f c')
      hK hKne (fun c => (stableComponentSet_nonempty f c).image _) _ hj
    intro c
    have hsub : stableComponentSet f c ⊆ robustLocus f :=
      heq ▸ stableComponentSet_subset_stableCore f c
    obtain ⟨c', hc'⟩ := connected_subset_robustLocus_subset_component f
      (isConnected_stableComponentSet f c) hsub
    exact ⟨c', closure_mono (Set.image_mono hc')⟩
  · apply W_le_of_domination
      (fun c' => f '' componentSet f c')
      (fun c => f '' stableComponentSet f c)
      hK hKne (fun c' => (componentSet_nonempty f c').image _) _ hj
    intro c'
    obtain ⟨c, hc, -⟩ := connected_subset_stableCore_subset_component f
      (isConnected_componentSet f c')
      ((componentSet_subset_robustLocus f c').trans (robustLocus_subset_stableCore f))
    exact ⟨c, closure_mono (Set.image_mono hc)⟩

/-- Glaeser refinement commutes with inverse image under any continuous open surjection. -/
theorem glaeserStep_comp_open_surj (f : P → X) {q : Q → P}
    (hq_cont : Continuous q) (hq_open : IsOpenMap q) (hq_surj : Function.Surjective q)
    (S : Set P) :
    glaeserStep (f ∘ q) (q ⁻¹' S) = q ⁻¹' (glaeserStep f S) := by
  have hrange : closure (Set.range (f ∘ q)) = closure (Set.range f) := by
    rw [range_comp_of_surjective f hq_surj]
  ext u
  rw [Set.mem_preimage, mem_glaeserStep_iff, mem_glaeserStep_iff]
  simp only [Set.mem_preimage, hrange]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h U hU
    have hpre : q ⁻¹' U ∈ nhds u := hq_cont.continuousAt hU
    have him := h (q ⁻¹' U) hpre
    have hEq : (f ∘ q) '' (q ⁻¹' U ∩ q ⁻¹' S) = f '' (U ∩ S) := by
      rw [← Set.preimage_inter, Set.image_comp f q, Set.image_preimage_eq _ hq_surj]
    rwa [hEq] at him
  · intro h V hV
    have hqV : q '' V ∈ nhds (q u) := hq_open.image_mem_nhds hV
    have him := h (q '' V) hqV
    refine Filter.mem_of_superset him ?_
    rintro y ⟨p, ⟨⟨v, hvV, rfl⟩, hpS⟩, rfl⟩
    exact ⟨v, ⟨hvV, hpS⟩, rfl⟩

/-- Every finite Glaeser iterate commutes with inverse image under a continuous open surjection. -/
theorem glaeserIter_comp_open_surj (f : P → X) {q : Q → P}
    (hq_cont : Continuous q) (hq_open : IsOpenMap q) (hq_surj : Function.Surjective q)
    (i : ℕ) :
    glaeserIter (f ∘ q) i = q ⁻¹' (glaeserIter f i) := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [glaeserIter_succ, glaeserIter_succ, ih, glaeserStep_comp_open_surj f hq_cont hq_open hq_surj]

/-- The stable core commutes with inverse image under a continuous open surjection:
`M_{f ∘ q} = q ⁻¹' M_f`. -/
theorem stableCore_comp_open_surj (f : P → X) {q : Q → P}
    (hq_cont : Continuous q) (hq_open : IsOpenMap q) (hq_surj : Function.Surjective q) :
    stableCore (f ∘ q) = q ⁻¹' (stableCore f) := by
  apply Set.Subset.antisymm
  · intro u hu
    exact image_stableCore_comp_subset f hq_cont hq_surj ⟨u, hu, rfl⟩
  · apply subset_stableCore_of_isOpenMap
    rw [isOpenMap_restrictToTarget_iff_glaeserStep_eq,
      glaeserStep_comp_open_surj f hq_cont hq_open hq_surj, glaeserStep_stableCore]

/-- Connected-fiber open surjections preserve `W_M` identically. -/
theorem W_M_eq_of_open_surj_connected_fibers {X : Type*} [PseudoMetricSpace X] (f : P → X)
    {q : Q → P} (hq_cont : Continuous q) (hq_open : IsOpenMap q)
    (hq_surj : Function.Surjective q) (hfib : ∀ p : P, IsConnected (q ⁻¹' {p}))
    {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    [Nonempty (ConnectedComponents (stableCore f))]
    [Nonempty (ConnectedComponents (stableCore (f ∘ q)))]
    {j : ℕ} (hj : 1 ≤ j) :
    W_M (f ∘ q) K j = W_M f K j := by
  have hM := stableCore_comp_open_surj f hq_cont hq_open hq_surj
  apply le_antisymm _ (W_M_le_W_M_comp f hq_cont hq_surj hK hKne hj)
  apply W_le_of_domination
    (fun c => f '' stableComponentSet f c)
    (fun c' => (f ∘ q) '' stableComponentSet (f ∘ q) c')
    hK hKne (fun c => (stableComponentSet_nonempty f c).image _) _ hj
  intro c
  have hpre_conn : IsConnected (q ⁻¹' stableComponentSet f c) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨p, hp⟩ := stableComponentSet_nonempty f c
      obtain ⟨u, rfl⟩ := hq_surj p
      exact ⟨u, hp⟩
    · intro U V hU hV hsub hmeetU hmeetV
      have hU_open : IsOpen (q '' U) := hq_open U hU
      have hV_open : IsOpen (q '' V) := hq_open V hV
      have hC_sub : stableComponentSet f c ⊆ q '' U ∪ q '' V := by
        intro p hpC
        obtain ⟨u, rfl⟩ := hq_surj p
        rcases hsub hpC with huU | huV
        · exact Or.inl ⟨u, huU, rfl⟩
        · exact Or.inr ⟨u, huV, rfl⟩
      have hC_meetU : (stableComponentSet f c ∩ q '' U).Nonempty := by
        obtain ⟨u, huC, huU⟩ := hmeetU
        exact ⟨q u, huC, u, huU, rfl⟩
      have hC_meetV : (stableComponentSet f c ∩ q '' V).Nonempty := by
        obtain ⟨u, huC, huV⟩ := hmeetV
        exact ⟨q u, huC, u, huV, rfl⟩
      obtain ⟨p, hpC, ⟨u₁, hu₁U, hqu₁⟩, ⟨u₂, hu₂V, hqu₂⟩⟩ :=
        (isConnected_stableComponentSet f c).isPreconnected (q '' U) (q '' V)
          hU_open hV_open hC_sub hC_meetU hC_meetV
      have hfib_sub : q ⁻¹' {p} ⊆ U ∪ V := fun w hw => by
        have hqw : q w = p := hw
        exact hsub (show q w ∈ stableComponentSet f c by rw [hqw]; exact hpC)
      obtain ⟨w, hw_fib, hwUV⟩ := (hfib p).isPreconnected U V hU hV hfib_sub
        ⟨u₁, hqu₁, hu₁U⟩ ⟨u₂, hqu₂, hu₂V⟩
      have hqw : q w = p := hw_fib
      exact ⟨w, show q w ∈ stableComponentSet f c by rw [hqw]; exact hpC, hwUV⟩
  have hpre_sub : q ⁻¹' stableComponentSet f c ⊆ stableCore (f ∘ q) := by
    rw [hM]
    exact Set.preimage_mono (stableComponentSet_subset_stableCore f c)
  obtain ⟨c', hc', -⟩ := connected_subset_stableCore_subset_component (f ∘ q) hpre_conn hpre_sub
  refine ⟨c', closure_mono ?_⟩
  dsimp only
  rw [Set.image_comp f q]
  apply Set.image_mono
  intro p hp
  obtain ⟨u, rfl⟩ := hq_surj p
  exact ⟨u, hc' hp, rfl⟩

end OpenSurjectionCommutation

section Counterexamples

/-- Counterexample 1 (`STABLE-CORE.md`, §1): arbitrary coarsening `P = L` with `f = id`
on a connected space always yields a single strategy with `W_1^M(id, K) = 0`. -/
theorem coarsening_id_single_strategy {L : Type*} [PseudoMetricSpace L] [ConnectedSpace L]
    {K : Set L} (hK : IsCompact K) (hKne : K.Nonempty) :
    stableCore (id : L → L) = Set.univ ∧
      ∀ [Nonempty (ConnectedComponents (stableCore (id : L → L)))],
        W_M (id : L → L) K 1 = 0 := by
  have hid_open : IsOpenMap (restrictToTarget (id : L → L) Set.univ) := by
    rw [isOpenMap_restrictToTarget_iff_subset_glaeserStep]
    intro p _
    rw [mem_glaeserStep_iff]
    refine ⟨trivial, fun U hU => ?_⟩
    rw [Set.inter_univ, Set.image_id]
    exact nhdsWithin_le_nhds hU
  have hM : stableCore (id : L → L) = Set.univ :=
    Set.Subset.antisymm (Set.subset_univ _) (subset_stableCore_of_isOpenMap id hid_open)
  refine ⟨hM, ?_⟩
  intro inst
  obtain ⟨p₀⟩ := inst
  have hcomp_eq : stableComponentSet (id : L → L) p₀ = Set.univ := by
    have huniv_conn : IsConnected (Set.univ : Set L) := isConnected_univ
    obtain ⟨c, hc, -⟩ := connected_subset_stableCore_subset_component (id : L → L)
      huniv_conn hM.symm.subset
    have hpc : p₀ = c := by
      by_contra hne
      obtain ⟨x, hx⟩ := stableComponentSet_nonempty (id : L → L) p₀
      exact Set.disjoint_left.mp (stableComponentSet_disjoint_of_ne id hne) hx (hc trivial)
    rw [hpc]
    exact Set.Subset.antisymm (Set.subset_univ _) hc
  have hW0 : W_M (id : L → L) K 1 ≤ 0 := by
    have hmem : menuErr (fun c => (id : L → L) '' stableComponentSet id c)
        K {p₀} (Finset.singleton_nonempty p₀) ≤ 0 := by
      unfold menuErr
      apply csSup_le (hKne.image _)
      rintro _ ⟨x, -, rfl⟩
      simp only [menuPointErr, Finset.inf'_singleton, strategyErr, closedAttainable,
        hcomp_eq, Set.image_id, closure_univ]
      rw [Metric.infDist_zero_of_mem (Set.mem_univ x)]
    calc W_M (id : L → L) K 1
        ≤ menuErr (fun c => (id : L → L) '' stableComponentSet id c)
            K {p₀} (Finset.singleton_nonempty p₀) := by
          unfold W_M W
          apply csInf_le
          · refine ⟨0, ?_⟩
            rintro _ ⟨T, hTne, -, rfl⟩
            unfold menuErr
            obtain ⟨x₀, hx₀⟩ := hKne
            exact le_trans (menuPointErr_nonneg _ T hTne x₀)
              (le_csSup (hK.image (continuous_menuPointErr _ T hTne)).bddAbove ⟨x₀, hx₀, rfl⟩)
          · exact ⟨{p₀}, Finset.singleton_nonempty p₀, by simp, rfl⟩
      _ ≤ 0 := hmem
  have hW_nonneg : 0 ≤ W_M (id : L → L) K 1 := by
    unfold W_M W
    apply le_csInf
    · exact ⟨_, {p₀}, Finset.singleton_nonempty p₀, by simp, rfl⟩
    · rintro _ ⟨T, hTne, -, rfl⟩
      unfold menuErr
      obtain ⟨x₀, hx₀⟩ := hKne
      exact le_trans (menuPointErr_nonneg _ T hTne x₀)
        (le_csSup (hK.image (continuous_menuPointErr _ T hTne)).bddAbove ⟨x₀, hx₀, rfl⟩)
  exact le_antisymm hW0 hW_nonneg

/-- Counterexample 2 (`STABLE-CORE.md`, §1): the monotone surjection
`q(t) = sgn(t) max(|t| - 1, 0)` on `ℝ`. -/
noncomputable def deadzoneMap (t : ℝ) : ℝ :=
  if 1 ≤ t then t - 1 else if t ≤ -1 then t + 1 else 0

lemma deadzoneMap_of_ge {t : ℝ} (h : 1 ≤ t) : deadzoneMap t = t - 1 := by
  unfold deadzoneMap; exact ite_eq_left h

lemma deadzoneMap_of_le {t : ℝ} (h : t ≤ -1) : deadzoneMap t = t + 1 := by
  unfold deadzoneMap
  rw [ite_eq_right (by linarith), ite_eq_left h]

lemma deadzoneMap_of_Icc {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 1) : deadzoneMap t = 0 := by
  unfold deadzoneMap
  split_ifs with ha hb <;> linarith

lemma deadzoneMap_eq_max_min (t : ℝ) :
    deadzoneMap t = max (t - 1) 0 + min (t + 1) 0 := by
  unfold deadzoneMap
  split_ifs with h1 h2
  · rw [max_eq_left (by linarith), min_eq_right (by linarith)]; ring
  · rw [max_eq_right (by linarith), min_eq_left (by linarith)]; ring
  · rw [max_eq_right (by linarith), min_eq_right (by linarith)]; ring

lemma continuous_deadzoneMap : Continuous deadzoneMap := by
  have h : deadzoneMap = fun t => max (t - 1) 0 + min (t + 1) 0 := funext deadzoneMap_eq_max_min
  rw [h]
  exact ((continuous_id.sub continuous_const).max continuous_const).add
    ((continuous_id.add continuous_const).min continuous_const)

lemma surjective_deadzoneMap : Function.Surjective deadzoneMap := by
  intro y
  by_cases hy : 0 ≤ y
  · exact ⟨y + 1, by rw [deadzoneMap_of_ge (by linarith)]; ring⟩
  · exact ⟨y - 1, by rw [deadzoneMap_of_le (by linarith)]; ring⟩

lemma deadzoneMap_preimage_eq (y : ℝ) :
    deadzoneMap ⁻¹' {y} =
      if 0 < y then {y + 1} else if y < 0 then {y - 1} else Set.Icc (-1 : ℝ) 1 := by
  ext t
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  by_cases hypos : 0 < y
  · rw [ite_eq_left hypos, Set.mem_singleton_iff]
    constructor
    · intro h
      unfold deadzoneMap at h
      split_ifs at h with h1 h2 <;> linarith
    · rintro rfl
      rw [deadzoneMap_of_ge (by linarith)]; ring
  · by_cases hyneg : y < 0
    · rw [ite_eq_right hypos, ite_eq_left hyneg, Set.mem_singleton_iff]
      constructor
      · intro h
        unfold deadzoneMap at h
        split_ifs at h with h1 h2 <;> linarith
      · rintro rfl
        rw [deadzoneMap_of_le (by linarith)]; ring
    · have hy0 : y = 0 := by linarith
      subst hy0
      rw [ite_eq_right hypos, ite_eq_right hyneg, Set.mem_Icc]
      constructor
      · intro h
        unfold deadzoneMap at h
        split_ifs at h with h1 h2 <;> constructor <;> linarith
      · rintro ⟨h1, h2⟩
        exact deadzoneMap_of_Icc h1 h2

lemma isConnected_deadzoneMap_fiber (y : ℝ) : IsConnected (deadzoneMap ⁻¹' {y}) := by
  rw [deadzoneMap_preimage_eq]
  split_ifs
  · exact isConnected_singleton
  · exact isConnected_singleton
  · exact isConnected_Icc (by norm_num)

lemma isProperMap_deadzoneMap : IsProperMap deadzoneMap := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨continuous_deadzoneMap, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  have hsub : deadzoneMap ⁻¹' K ⊆ Set.Icc (-(R + 1)) (R + 1) := by
    intro t ht
    have hmem : deadzoneMap t ∈ Metric.closedBall (0 : ℝ) R := hR ht
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    unfold deadzoneMap at hmem
    simp only [Set.mem_Icc]
    split_ifs at hmem with h1 h2
    · rw [abs_le] at hmem; constructor <;> linarith
    · rw [abs_le] at hmem; constructor <;> linarith
    · rw [abs_le] at hmem; constructor <;> linarith
  exact isCompact_Icc.of_isClosed_subset (hK.isClosed.preimage continuous_deadzoneMap) hsub

/-- For `deadzoneMap`, the entire preimage `[-1, 1]` of `0` fails pointwise openness,
so `O_q = R_q = M_q = (-∞, -1) ∪ (1, ∞)`. -/
theorem deadzoneMap_loci :
    openLocus deadzoneMap = { t : ℝ | t < -1 ∨ 1 < t } ∧
    robustLocus deadzoneMap = { t : ℝ | t < -1 ∨ 1 < t } ∧
    stableCore deadzoneMap = { t : ℝ | t < -1 ∨ 1 < t } := by
  have hrange : closure (Set.range deadzoneMap) = Set.univ := by
    rw [surjective_deadzoneMap.range_eq, closure_univ]
  have hO : openLocus deadzoneMap = { t : ℝ | t < -1 ∨ 1 < t } := by
    ext t
    simp only [openLocus, Set.mem_ofPred_eq, IsOpenAtInTarget, hrange, nhdsWithin_univ]
    constructor
    · intro ht
      by_contra hnot
      push Not at hnot
      have hqt : deadzoneMap t = 0 := deadzoneMap_of_Icc hnot.1 hnot.2
      by_cases ht1 : t = 1
      · subst ht1
        have hmem := ht (Set.Ioo (0 : ℝ) 2) (Ioo_mem_nhds (by norm_num) (by norm_num))
        rw [hqt] at hmem
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
        have hneg : -(ε / 2) ∈ deadzoneMap '' Set.Ioo (0 : ℝ) 2 := by
          apply hball
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_neg,
            abs_of_pos (half_pos hε)]
          exact half_lt_self hε
        obtain ⟨s, ⟨hs0, -⟩, hqs⟩ := hneg
        unfold deadzoneMap at hqs
        split_ifs at hqs with h1 h2 <;> linarith
      · by_cases htm1 : t = -1
        · subst htm1
          have hmem := ht (Set.Ioo (-2 : ℝ) 0) (Ioo_mem_nhds (by norm_num) (by norm_num))
          rw [hqt] at hmem
          obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
          have hpos : ε / 2 ∈ deadzoneMap '' Set.Ioo (-2 : ℝ) 0 := by
            apply hball
            rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
            exact half_lt_self hε
          obtain ⟨s, ⟨-, hs0⟩, hqs⟩ := hpos
          unfold deadzoneMap at hqs
          split_ifs at hqs with h1 h2 <;> linarith
        · have hmem := ht (Set.Ioo (-1 : ℝ) 1)
            (Ioo_mem_nhds (lt_of_le_of_ne hnot.1 (Ne.symm htm1)) (lt_of_le_of_ne hnot.2 ht1))
          rw [hqt] at hmem
          obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
          have hpos : ε / 2 ∈ deadzoneMap '' Set.Ioo (-1 : ℝ) 1 := by
            apply hball
            rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
            exact half_lt_self hε
          obtain ⟨s, ⟨hs1, hs2⟩, hqs⟩ := hpos
          unfold deadzoneMap at hqs
          split_ifs at hqs with h1 h2 <;> linarith
    · rintro (hlt | hgt) U hU
      · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
        let δ := min ε ((-1 - t) / 2)
        have hδ : 0 < δ := lt_min hε (by linarith)
        rw [Metric.mem_nhds_iff]
        refine ⟨δ, hδ, fun y hy => ?_⟩
        have hqt : deadzoneMap t = t + 1 := deadzoneMap_of_le (by linarith)
        rw [hqt, Metric.mem_ball, Real.dist_eq] at hy
        have hs_lt : y - 1 < -1 := by
          have := abs_lt.mp hy
          have : δ ≤ (-1 - t) / 2 := min_le_right _ _
          linarith
        have hs_ball : y - 1 ∈ Metric.ball t ε := by
          rw [Metric.mem_ball, Real.dist_eq]
          have : y - 1 - t = y - (t + 1) := by ring
          rw [this]
          exact lt_of_lt_of_le hy (min_le_left _ _)
        exact ⟨y - 1, hball hs_ball, by rw [deadzoneMap_of_le (by linarith)]; ring⟩
      · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
        let δ := min ε ((t - 1) / 2)
        have hδ : 0 < δ := lt_min hε (by linarith)
        rw [Metric.mem_nhds_iff]
        refine ⟨δ, hδ, fun y hy => ?_⟩
        have hqt : deadzoneMap t = t - 1 := deadzoneMap_of_ge (by linarith)
        rw [hqt, Metric.mem_ball, Real.dist_eq] at hy
        have hs_gt : 1 < y + 1 := by
          have := abs_lt.mp hy
          have : δ ≤ (t - 1) / 2 := min_le_right _ _
          linarith
        have hs_ball : y + 1 ∈ Metric.ball t ε := by
          rw [Metric.mem_ball, Real.dist_eq]
          have : y + 1 - t = y - (t - 1) := by ring
          rw [this]
          exact lt_of_lt_of_le hy (min_le_left _ _)
        exact ⟨y + 1, hball hs_ball, by rw [deadzoneMap_of_ge (by linarith)]; ring⟩
  have hopen : IsOpen ({ t : ℝ | t < -1 ∨ 1 < t }) :=
    (isOpen_lt continuous_id continuous_const).union (isOpen_lt continuous_const continuous_id)
  have hR : robustLocus deadzoneMap = { t : ℝ | t < -1 ∨ 1 < t } := by
    unfold robustLocus
    rw [hO, hopen.interior_eq]
  have hM : stableCore deadzoneMap = { t : ℝ | t < -1 ∨ 1 < t } :=
    Set.Subset.antisymm (hO ▸ stableCore_subset_openLocus deadzoneMap)
      (hR ▸ robustLocus_subset_stableCore deadzoneMap)
  exact ⟨hO, hR, hM⟩

/-- On the unit sphere `K = {-1, 1} ⊆ ℝ`, `deadzoneMap` has a strictly positive gap
`W_1^R(deadzoneMap, K) = 1 > 0 = W_inf_R(deadzoneMap, K)`, even though
`deadzoneMap = id ∘ deadzoneMap` is a proper continuous surjection with connected fibers
and `W_1^M(id, K) = 0`. -/
theorem deadzoneMap_strict_gap :
    let K : Set ℝ := {-1, 1}
    W_inf_R deadzoneMap K = 0 ∧ W_R deadzoneMap K 1 = 1 := by
  intro K
  have hR := deadzoneMap_loci.2.1
  have hK_comp : IsCompact K := isCompact_singleton.insert (-1 : ℝ)
  have hdense : closure (deadzoneMap '' robustLocus deadzoneMap) = Set.univ := by
    apply Set.Subset.antisymm (Set.subset_univ _)
    intro y _
    by_cases hy : y = 0
    · subst hy
      rw [Metric.mem_closure_iff]
      intro ε hε
      refine ⟨ε / 2, ⟨1 + ε / 2, ?_, ?_⟩, ?_⟩
      · rw [hR]; right; linarith
      · rw [deadzoneMap_of_ge (by linarith)]; ring
      · rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (half_pos hε)]; exact half_lt_self hε
    · apply subset_closure
      rcases lt_or_gt_of_ne hy with hneg | hpos
      · exact ⟨y - 1, by rw [hR]; left; linarith, by rw [deadzoneMap_of_le (by linarith)]; ring⟩
      · exact ⟨y + 1, by rw [hR]; right; linarith, by rw [deadzoneMap_of_ge (by linarith)]; ring⟩
  have hWinf : W_inf_R deadzoneMap K = 0 := by
    unfold W_inf_R W_inf globalClosure
    rw [← Set.image_iUnion, iUnion_componentSet, hdense]
    have hK_img : (fun x : ℝ => Metric.infDist x Set.univ) '' K = {0} := by
      ext y
      simp only [K, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, -, rfl⟩
        exact Metric.infDist_zero_of_mem (Set.mem_univ x)
      · rintro rfl
        exact ⟨1, Or.inr rfl, Metric.infDist_zero_of_mem (Set.mem_univ (1 : ℝ))⟩
    rw [hK_img, csSup_singleton]
  have hcomp_bound : ∀ c : ConnectedComponents (robustLocus deadzoneMap),
      (deadzoneMap '' componentSet deadzoneMap c ⊆ Set.Iio (0 : ℝ)) ∨
      (deadzoneMap '' componentSet deadzoneMap c ⊆ Set.Ioi (0 : ℝ)) := by
    intro c
    have hsub := componentSet_subset_robustLocus deadzoneMap c
    rw [hR] at hsub
    have hconn := (isConnected_componentSet deadzoneMap c).isPreconnected
    have hU : IsOpen (Set.Iio (-1 : ℝ)) := isOpen_Iio
    have hV : IsOpen (Set.Ioi (1 : ℝ)) := isOpen_Ioi
    have hdisj : componentSet deadzoneMap c ∩ (Set.Iio (-1 : ℝ) ∩ Set.Ioi (1 : ℝ)) = ∅ := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioi, Set.mem_empty_iff_false,
        iff_false, not_and]; intro _ h1 h2; linarith
    rcases isPreconnected_subset_left_or_right hconn hU hV hsub hdisj with hL | hR'
    · left
      rintro y ⟨t, ht, rfl⟩
      have ht' : t < -1 := hL ht
      rw [deadzoneMap_of_le (by linarith)]
      show t + 1 < 0; linarith
    · right
      rintro y ⟨t, ht, rfl⟩
      have ht' : 1 < t := hR' ht
      rw [deadzoneMap_of_ge (by linarith)]
      show 0 < t - 1; linarith
  have hW1_ge : 1 ≤ W_R deadzoneMap K 1 := by
    unfold W_R W
    let c₀ : ConnectedComponents (robustLocus deadzoneMap) :=
      ConnectedComponents.mk ⟨2, by rw [hR]; right; norm_num⟩
    apply le_csInf
    · exact ⟨_, {c₀}, Finset.singleton_nonempty c₀, by simp, rfl⟩
    · rintro _ ⟨T, hTne, hTcard, rfl⟩
      have hcard1 : T.card = 1 := le_antisymm hTcard (Finset.one_le_card.mpr hTne)
      obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hcard1
      have hbdd : BddAbove ((menuPointErr (fun c => deadzoneMap '' componentSet deadzoneMap c)
          {c} (Finset.singleton_nonempty c)) '' K) :=
        (hK_comp.image (continuous_menuPointErr _ _ _)).bddAbove
      rcases hcomp_bound c with hneg | hpos
      · have hcl : closure (deadzoneMap '' componentSet deadzoneMap c) ⊆ Set.Iic (0 : ℝ) :=
          closure_minimal (hneg.trans Set.Iio_subset_Iic_self) isClosed_Iic
        have h1K : (1 : ℝ) ∈ K := Or.inr rfl
        calc (1 : ℝ)
            ≤ Metric.infDist (1 : ℝ) (Set.Iic (0 : ℝ)) := by
              rw [Metric.le_infDist ⟨0, le_rfl⟩]
              intro z hz
              rw [Real.dist_eq, abs_of_nonneg (by linarith [Set.mem_Iic.mp hz])]
              linarith [Set.mem_Iic.mp hz]
          _ ≤ Metric.infDist (1 : ℝ) (closure (deadzoneMap '' componentSet deadzoneMap c)) :=
              Metric.infDist_le_infDist_of_subset hcl
                ((componentSet_nonempty deadzoneMap c).image _).closure
          _ = menuPointErr (fun c => deadzoneMap '' componentSet deadzoneMap c)
                {c} (Finset.singleton_nonempty c) 1 := by
              simp [menuPointErr, strategyErr, closedAttainable]
          _ ≤ menuErr (fun c => deadzoneMap '' componentSet deadzoneMap c)
                K {c} (Finset.singleton_nonempty c) :=
              le_csSup hbdd ⟨1, h1K, rfl⟩
      · have hcl : closure (deadzoneMap '' componentSet deadzoneMap c) ⊆ Set.Ici (0 : ℝ) :=
          closure_minimal (hpos.trans Set.Ioi_subset_Ici_self) isClosed_Ici
        have hm1K : (-1 : ℝ) ∈ K := Or.inl rfl
        calc (1 : ℝ)
            ≤ Metric.infDist (-1 : ℝ) (Set.Ici (0 : ℝ)) := by
              rw [Metric.le_infDist ⟨0, le_rfl⟩]
              intro z hz
              rw [Real.dist_eq, abs_of_nonpos (by linarith [Set.mem_Ici.mp hz])]
              linarith [Set.mem_Ici.mp hz]
          _ ≤ Metric.infDist (-1 : ℝ) (closure (deadzoneMap '' componentSet deadzoneMap c)) :=
              Metric.infDist_le_infDist_of_subset hcl
                ((componentSet_nonempty deadzoneMap c).image _).closure
          _ = menuPointErr (fun c => deadzoneMap '' componentSet deadzoneMap c)
                {c} (Finset.singleton_nonempty c) (-1) := by
              simp [menuPointErr, strategyErr, closedAttainable]
          _ ≤ menuErr (fun c => deadzoneMap '' componentSet deadzoneMap c)
                K {c} (Finset.singleton_nonempty c) :=
              le_csSup hbdd ⟨-1, hm1K, rfl⟩
  have hW1_le : W_R deadzoneMap K 1 ≤ 1 := by
    let c₀ : ConnectedComponents (robustLocus deadzoneMap) :=
      ConnectedComponents.mk ⟨2, by rw [hR]; right; norm_num⟩
    have hIoi_sub : Set.Ioi (1 : ℝ) ⊆ componentSet deadzoneMap c₀ := by
      have hsub : Set.Ioi (1 : ℝ) ⊆ robustLocus deadzoneMap := fun t ht => by
        rw [hR]; exact Or.inr ht
      obtain ⟨c₁, hc₁⟩ := connected_subset_robustLocus_subset_component deadzoneMap
        isConnected_Ioi hsub
      have h2 : (2 : ℝ) ∈ Set.Ioi (1 : ℝ) := by norm_num
      have hceq : c₁ = c₀ := by
        by_contra hne
        exact Set.disjoint_left.mp (componentSet_disjoint_of_ne deadzoneMap hne)
          (hc₁ h2) ⟨by rw [hR]; right; norm_num, rfl⟩
      exact hceq ▸ hc₁
    have h0_mem : (0 : ℝ) ∈ closure (deadzoneMap '' componentSet deadzoneMap c₀) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      refine ⟨ε / 2, ⟨1 + ε / 2, hIoi_sub (by show 1 < 1 + ε / 2; linarith), ?_⟩, ?_⟩
      · rw [deadzoneMap_of_ge (by linarith)]; ring
      · rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (half_pos hε)]; exact half_lt_self hε
    have h1_mem : (1 : ℝ) ∈ closure (deadzoneMap '' componentSet deadzoneMap c₀) := by
      apply subset_closure
      refine ⟨2, hIoi_sub (by norm_num), ?_⟩
      rw [deadzoneMap_of_ge (by norm_num)]; norm_num
    have hmenu_le : menuErr (fun c => deadzoneMap '' componentSet deadzoneMap c)
        K {c₀} (Finset.singleton_nonempty c₀) ≤ 1 := by
      unfold menuErr
      have hKne : K.Nonempty := ⟨1, Or.inr rfl⟩
      apply csSup_le (hKne.image _)
      rintro _ ⟨x, hx, rfl⟩
      simp only [menuPointErr, Finset.inf'_singleton, strategyErr, closedAttainable]
      rcases hx with rfl | rfl
      · calc Metric.infDist (-1 : ℝ) (closure (deadzoneMap '' componentSet deadzoneMap c₀))
            ≤ dist (-1 : ℝ) 0 := Metric.infDist_le_dist_of_mem h0_mem
          _ = 1 := by norm_num
      · calc Metric.infDist (1 : ℝ) (closure (deadzoneMap '' componentSet deadzoneMap c₀))
            ≤ dist (1 : ℝ) 1 := Metric.infDist_le_dist_of_mem h1_mem
          _ = 0 := dist_self 1
          _ ≤ 1 := zero_le_one
    calc W_R deadzoneMap K 1
        ≤ menuErr (fun c => deadzoneMap '' componentSet deadzoneMap c)
            K {c₀} (Finset.singleton_nonempty c₀) := by
          unfold W_R W
          apply csInf_le
          · refine ⟨0, ?_⟩
            rintro _ ⟨T, hTne, -, rfl⟩
            unfold menuErr
            exact le_trans (menuPointErr_nonneg _ T hTne 1)
              (le_csSup (hK_comp.image (continuous_menuPointErr _ T hTne)).bddAbove ⟨1, Or.inr rfl, rfl⟩)
          · exact ⟨{c₀}, Finset.singleton_nonempty c₀, by simp, rfl⟩
      _ ≤ 1 := hmenu_le
  exact ⟨hWinf, le_antisymm hW1_le hW1_ge⟩

end Counterexamples

end StructureCompetition
