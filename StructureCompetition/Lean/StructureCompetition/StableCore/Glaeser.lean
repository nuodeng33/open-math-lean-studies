module

public import StructureCompetition.Presentation
public import Mathlib.Order.FixedPoints

/-!
# Glaeser Refinement and Stable Core (§1 of `STABLE-CORE.md`)

Formalizes the Glaeser refinement operator keeping the target closure
`L = closure (Set.range f)` fixed at every step:
- `IsOpenAtOnInTarget f S p` and `glaeserStep f S`
- Metric fiber-distance characterization (`mem_glaeserStep_iff_tendsto_infEDist`)
- Finite iterates `glaeserIter f i` (`P_i`)
- The stable core `stableCore f` (`M`), proved unconditionally to be the largest subset
  on which `f` is open into `L`, and the greatest fixed point of `glaeserStep f`
- Finite stabilization: `glaeserIter f (d + 1) = glaeserIter f d → stableCore f = glaeserIter f d`
- The pure topological glueing lemma and abstract dimension-drop stabilization from the
  "Dimension check" of `STABLE-CORE.md`
- Connected components of `stableCore f` (`stableComponentSet`) and covering of `L`.
-/

@[expose] public section

namespace StructureCompetition

section GlaeserCore

variable {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]

/-- Pointwise openness of `f|_S` at `p ∈ S` into the fixed target closure
`L = closure (Set.range f)`. -/
def IsOpenAtOnInTarget (f : P → X) (S : Set P) (p : P) : Prop :=
  p ∈ S ∧ ∀ U ∈ nhdsWithin p S, f '' U ∈ nhdsWithin (f p) (closure (Set.range f))

/-- One step of Glaeser refinement on `S ⊆ P`, keeping `L = closure (Set.range f)` fixed. -/
def glaeserStep (f : P → X) (S : Set P) : Set P :=
  { p | IsOpenAtOnInTarget f S p }

lemma mem_glaeserStep_iff (f : P → X) (S : Set P) (p : P) :
    p ∈ glaeserStep f S ↔
      p ∈ S ∧ ∀ U ∈ nhds p, f '' (U ∩ S) ∈ nhdsWithin (f p) (closure (Set.range f)) := by
  constructor
  · rintro ⟨hpS, h⟩
    refine ⟨hpS, fun U hU => h (U ∩ S) (Set.inter_comm S U ▸ inter_mem_nhdsWithin S hU)⟩
  · rintro ⟨hpS, h⟩
    refine ⟨hpS, fun V hV => ?_⟩
    rw [mem_nhdsWithin] at hV
    obtain ⟨U, hU_open, hpU, hUS⟩ := hV
    exact Filter.mem_of_superset (h U (hU_open.mem_nhds hpU)) (Set.image_mono hUS)

lemma glaeserStep_subset (f : P → X) (S : Set P) : glaeserStep f S ⊆ S :=
  fun _ hp => hp.1

lemma glaeserStep_mono (f : P → X) : Monotone (glaeserStep f) := by
  intro S₁ S₂ hsub p hp
  rw [mem_glaeserStep_iff] at hp ⊢
  refine ⟨hsub hp.1, fun U hU => ?_⟩
  exact Filter.mem_of_superset (hp.2 U hU)
    (Set.image_mono (Set.inter_subset_inter_right U hsub))

/-- `glaeserStep f` packaged as a monotone map `Set P →o Set P`. -/
def glaeserStepHom (f : P → X) : Set P →o Set P :=
  ⟨glaeserStep f, glaeserStep_mono f⟩

lemma glaeserStep_univ (f : P → X) : glaeserStep f Set.univ = openLocus f := by
  ext p
  rw [mem_glaeserStep_iff]
  simp only [Set.mem_univ, true_and, Set.inter_univ, openLocus, Set.mem_ofPred_eq, IsOpenAtInTarget]

/-- `restrictToTarget f S` is an open map if and only if `S ⊆ glaeserStep f S`. -/
theorem isOpenMap_restrictToTarget_iff_subset_glaeserStep (f : P → X) (S : Set P) :
    IsOpenMap (restrictToTarget f S) ↔ S ⊆ glaeserStep f S := by
  constructor
  · intro hopen p hpS
    rw [mem_glaeserStep_iff]
    refine ⟨hpS, fun U hU => ?_⟩
    obtain ⟨W, hW_sub, hW_open, hpW⟩ := mem_nhds_iff.mp hU
    let V : Set S := Subtype.val ⁻¹' W
    have hV_open : IsOpen V := hW_open.preimage continuous_subtypeVal
    have hIm_open : IsOpen (restrictToTarget f S '' V) := hopen V hV_open
    have hpV : (⟨p, hpS⟩ : S) ∈ V := hpW
    have hfp_mem : restrictToTarget f S ⟨p, hpS⟩ ∈ restrictToTarget f S '' V :=
      ⟨⟨p, hpS⟩, hpV, rfl⟩
    have hnhds_sub : restrictToTarget f S '' V ∈ nhds (restrictToTarget f S ⟨p, hpS⟩) :=
      hIm_open.mem_nhds hfp_mem
    rw [nhds_subtype_eq_comap, Filter.mem_comap] at hnhds_sub
    obtain ⟨T, hT_nhds, hT_sub⟩ := hnhds_sub
    rw [mem_nhdsWithin]
    obtain ⟨G, hG_sub, hG_open, hfpG⟩ := mem_nhds_iff.mp hT_nhds
    refine ⟨G, hG_open, hfpG, ?_⟩
    rintro y ⟨hyG, hyL⟩
    have hyT : (⟨y, hyL⟩ : closure (Set.range f)) ∈ restrictToTarget f S '' V :=
      hT_sub (hG_sub hyG)
    obtain ⟨⟨q, hqS⟩, hqV, hfq⟩ := hyT
    exact ⟨q, ⟨hW_sub hqV, hqS⟩, congrArg Subtype.val hfq⟩
  · intro hsub V hV
    rw [isOpen_iff_mem_nhds]
    rintro ⟨y, hyL⟩ ⟨⟨p, hpS⟩, hpV, hfp⟩
    have hfp_val : y = f p := (congrArg Subtype.val hfp).symm
    subst hfp_val
    obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hV
    have hpW : p ∈ W := by
      have : (⟨p, hpS⟩ : S) ∈ Subtype.val ⁻¹' W := hW_eq.symm ▸ hpV
      exact this
    have hp_step : p ∈ glaeserStep f S := hsub hpS
    rw [mem_glaeserStep_iff] at hp_step
    have hnbhd : f '' (W ∩ S) ∈ nhdsWithin (f p) (closure (Set.range f)) :=
      hp_step.2 W (hW_open.mem_nhds hpW)
    rw [mem_nhdsWithin] at hnbhd
    obtain ⟨G, hG_open, hfpG, hGL⟩ := hnbhd
    rw [nhds_subtype_eq_comap, Filter.mem_comap]
    refine ⟨G, hG_open.mem_nhds hfpG, ?_⟩
    rintro ⟨z, hzL⟩ hzG
    obtain ⟨q, ⟨hqW, hqS⟩, hfq⟩ := hGL ⟨hzG, hzL⟩
    have hqV : (⟨q, hqS⟩ : S) ∈ V := by
      rw [← hW_eq]
      exact hqW
    exact ⟨⟨q, hqS⟩, hqV, Subtype.ext hfq⟩

lemma isOpenMap_restrictToTarget_iff_glaeserStep_eq (f : P → X) (S : Set P) :
    IsOpenMap (restrictToTarget f S) ↔ glaeserStep f S = S := by
  rw [isOpenMap_restrictToTarget_iff_subset_glaeserStep]
  exact ⟨fun h => Set.Subset.antisymm (glaeserStep_subset f S) h, fun h => h.symm.subset⟩

/-- Finite iterates of Glaeser refinement: `P_0 = P`, `P_{i+1} = glaeserStep f P_i`. -/
def glaeserIter (f : P → X) : ℕ → Set P
  | 0 => Set.univ
  | i + 1 => glaeserStep f (glaeserIter f i)

@[simp] lemma glaeserIter_zero (f : P → X) : glaeserIter f 0 = Set.univ := rfl

@[simp] lemma glaeserIter_succ (f : P → X) (i : ℕ) :
    glaeserIter f (i + 1) = glaeserStep f (glaeserIter f i) := rfl

lemma glaeserIter_one (f : P → X) : glaeserIter f 1 = openLocus f :=
  glaeserStep_univ f

lemma glaeserIter_succ_subset (f : P → X) (i : ℕ) :
    glaeserIter f (i + 1) ⊆ glaeserIter f i :=
  glaeserStep_subset f (glaeserIter f i)

lemma glaeserIter_antitone (f : P → X) : Antitone (glaeserIter f) :=
  antitone_nat_of_succ_le (glaeserIter_succ_subset f)

lemma glaeserIter_eq_of_stabilized (f : P → X) {d : ℕ}
    (hstab : glaeserIter f (d + 1) = glaeserIter f d) :
    ∀ n ≥ d, glaeserIter f n = glaeserIter f d := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    rw [glaeserIter_succ, ih, ← glaeserIter_succ, hstab]

/-- The stable core `M` of `f`: the union of all subsets `S ⊆ P` on which
`restrictToTarget f S` is an open map into `L = closure (Set.range f)`. -/
def stableCore (f : P → X) : Set P :=
  ⋃ (S : Set P) (_ : IsOpenMap (restrictToTarget f S)), S

/-- Every subset on which `f` is open into `L` is contained in `stableCore f`. -/
theorem subset_stableCore_of_isOpenMap (f : P → X) {S : Set P}
    (hopen : IsOpenMap (restrictToTarget f S)) : S ⊆ stableCore f :=
  Set.subset_iUnion₂_of_subset S hopen le_rfl

/-- `f` restricted to `stableCore f` is an open map into `L`. -/
theorem isOpenMap_restrictToTarget_stableCore (f : P → X) :
    IsOpenMap (restrictToTarget f (stableCore f)) := by
  rw [isOpenMap_restrictToTarget_iff_subset_glaeserStep]
  intro p hp
  simp only [stableCore, Set.mem_iUnion] at hp
  obtain ⟨S, hS_open, hpS⟩ := hp
  have hS_sub : S ⊆ glaeserStep f S :=
    (isOpenMap_restrictToTarget_iff_subset_glaeserStep f S).mp hS_open
  exact glaeserStep_mono f (subset_stableCore_of_isOpenMap f hS_open) (hS_sub hpS)

lemma glaeserStep_stableCore (f : P → X) : glaeserStep f (stableCore f) = stableCore f :=
  (isOpenMap_restrictToTarget_iff_glaeserStep_eq f (stableCore f)).mp
    (isOpenMap_restrictToTarget_stableCore f)

/-- `stableCore f` is the greatest fixed point of the monotone operator `glaeserStep f`. -/
theorem stableCore_eq_gfp (f : P → X) :
    stableCore f = OrderHom.gfp (glaeserStepHom f) := by
  apply le_antisymm
  · exact OrderHom.le_gfp (glaeserStepHom f)
      ((isOpenMap_restrictToTarget_iff_subset_glaeserStep f (stableCore f)).mp
        (isOpenMap_restrictToTarget_stableCore f))
  · apply subset_stableCore_of_isOpenMap
    rw [isOpenMap_restrictToTarget_iff_glaeserStep_eq]
    exact OrderHom.map_gfp (glaeserStepHom f)

/-- `R_f ⊆ M`. -/
theorem robustLocus_subset_stableCore (f : P → X) : robustLocus f ⊆ stableCore f :=
  subset_stableCore_of_isOpenMap f (isOpenMap_restrictToTarget_robustLocus f)

/-- `M ⊆ O_f`. -/
theorem stableCore_subset_openLocus (f : P → X) : stableCore f ⊆ openLocus f := by
  calc stableCore f = glaeserStep f (stableCore f) := (glaeserStep_stableCore f).symm
    _ ⊆ glaeserStep f Set.univ := glaeserStep_mono f (Set.subset_univ _)
    _ = openLocus f := glaeserStep_univ f

/-- Any open-restriction subset survives all finite Glaeser refinement steps. -/
theorem subset_glaeserIter_of_isOpenMap (f : P → X) {S : Set P}
    (hopen : IsOpenMap (restrictToTarget f S)) (i : ℕ) : S ⊆ glaeserIter f i := by
  induction i with
  | zero => exact Set.subset_univ S
  | succ k ih =>
    have hS : S ⊆ glaeserStep f S :=
      (isOpenMap_restrictToTarget_iff_subset_glaeserStep f S).mp hopen
    exact hS.trans (glaeserStep_mono f ih)

/-- `M ⊆ P_i` for every `i : ℕ`. -/
theorem stableCore_subset_glaeserIter (f : P → X) (i : ℕ) :
    stableCore f ⊆ glaeserIter f i :=
  subset_glaeserIter_of_isOpenMap f (isOpenMap_restrictToTarget_stableCore f) i

/-- If Glaeser refinement stabilizes at step `d` (`P_{d+1} = P_d`), then `M = P_d`. -/
theorem stableCore_eq_glaeserIter_of_stabilized (f : P → X) {d : ℕ}
    (hstab : glaeserIter f (d + 1) = glaeserIter f d) :
    stableCore f = glaeserIter f d := by
  apply Set.Subset.antisymm (stableCore_subset_glaeserIter f d)
  apply subset_stableCore_of_isOpenMap
  rw [isOpenMap_restrictToTarget_iff_glaeserStep_eq]
  exact hstab

end GlaeserCore

section MetricFiberCharacterization

variable {P X : Type*} [PseudoMetricSpace P] [TopologicalSpace X]

/-- Fiber-distance characterization of Glaeser refinement (`STABLE-CORE.md`, §1):
`p ∈ glaeserStep f S` iff `p ∈ S` and `infEDist p (S ∩ f⁻¹{y}) → 0` as `y → f p` in `L`,
where empty-fiber distance is `⊤` (`∞`). -/
theorem mem_glaeserStep_iff_tendsto_infEDist (f : P → X) (S : Set P) (p : P) :
    p ∈ glaeserStep f S ↔
      p ∈ S ∧ Filter.Tendsto (fun y => Metric.infEDist p (S ∩ f ⁻¹' {y}))
        (nhdsWithin (f p) (closure (Set.range f))) (nhds 0) := by
  rw [mem_glaeserStep_iff, ENNReal.tendsto_nhds_zero]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h ε hε
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact Filter.Eventually.of_forall fun _ => le_top
    · have hε_pos : (0 : ℝ) < ε.toReal := ENNReal.toReal_pos (ne_of_gt hε) hε_top
      have hnbhd := h (Metric.ball p ε.toReal) (Metric.ball_mem_nhds p hε_pos)
      filter_upwards [hnbhd] with y hy
      obtain ⟨q, ⟨hq_ball, hqS⟩, hfq⟩ := hy
      have hq_mem : q ∈ S ∩ f ⁻¹' {y} := ⟨hqS, hfq⟩
      have hle : Metric.infEDist p (S ∩ f ⁻¹' {y}) ≤ edist p q :=
        Metric.infEDist_le_edist_of_mem hq_mem
      have hlt : edist p q < ε := by
        rw [edist_dist, ← ENNReal.ofReal_toReal hε_top]
        exact (ENNReal.ofReal_lt_ofReal_iff hε_pos).mpr (Metric.mem_ball'.mp hq_ball)
      exact hle.trans hlt.le
  · intro h U hU
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU
    have hr2_pos : (0 : ENNReal) < ENNReal.ofReal (r / 2) :=
      ENNReal.ofReal_pos.mpr (half_pos hr_pos)
    have hev := h (ENNReal.ofReal (r / 2)) hr2_pos
    filter_upwards [hev] with y hy
    have hlt : Metric.infEDist p (S ∩ f ⁻¹' {y}) < ENNReal.ofReal r := by
      refine lt_of_le_of_lt hy ?_
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (half_lt_self hr_pos)
    obtain ⟨q, hq_mem, hq_dist⟩ := (Metric.infEDist_lt_iff).mp hlt
    have hq_ball : q ∈ Metric.ball p r := by
      rw [Metric.mem_ball', ← ENNReal.ofReal_lt_ofReal_iff hr_pos, ← edist_dist]
      exact hq_dist
    exact ⟨q, ⟨hr_sub hq_ball, hq_mem.1⟩, hq_mem.2⟩

end MetricFiberCharacterization

section DimensionCheck

variable {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]

/-- The bad target image at step `i`: `B_i = f(P_i \ P_{i+1})`. -/
def glaeserBadImage (f : P → X) (i : ℕ) : Set X :=
  f '' (glaeserIter f i \ glaeserIter f (i + 1))

lemma glaeserBadImage_eq_empty_iff (f : P → X) (i : ℕ) :
    glaeserBadImage f i = ∅ ↔ glaeserIter f (i + 1) = glaeserIter f i := by
  unfold glaeserBadImage
  rw [Set.image_eq_empty, Set.sdiff_eq_empty]
  exact ⟨fun h => Set.Subset.antisymm (glaeserIter_succ_subset f i) h, fun h => h ▸ le_rfl⟩

/-- An empty bad image `B_i = ∅` is permanent: `B_n = ∅` for all `n ≥ i`, and `M = P_i`. -/
theorem glaeserBadImage_empty_permanent (f : P → X) {i : ℕ}
    (hB : glaeserBadImage f i = ∅) :
    (∀ n ≥ i, glaeserBadImage f n = ∅) ∧ stableCore f = glaeserIter f i := by
  have hstab : glaeserIter f (i + 1) = glaeserIter f i :=
    (glaeserBadImage_eq_empty_iff f i).mp hB
  refine ⟨fun n hn => ?_, stableCore_eq_glaeserIter_of_stabilized f hstab⟩
  rw [glaeserBadImage_eq_empty_iff,
    glaeserIter_eq_of_stabilized f hstab (n + 1) (Nat.le_succ_of_le hn),
    glaeserIter_eq_of_stabilized f hstab n hn]

/-- Pure topological glueing lemma from the "Dimension check" of `STABLE-CORE.md`:
if `p ∈ P_{i+1}` and `f|_{P_{i+1}}` is open at `p` along `Z = closure (B_i)` (meaning every
relative neighborhood of `p` in `P_{i+1}` maps onto a neighborhood of `f p` in `Z ∩ L`),
then `p ∈ P_{i+2}`. Off `Z`, the hypothesis holds vacuously so every `p ∈ P_{i+1}` with
`f p ∉ closure (B_i)` automatically lies in `P_{i+2}`. -/
theorem mem_glaeserIter_succ_of_open_along_bad_closure (f : P → X) (i : ℕ) {p : P}
    (hp : p ∈ glaeserIter f (i + 1))
    (halong : ∀ U ∈ nhds p,
      f '' (U ∩ glaeserIter f (i + 1)) ∈
        nhdsWithin (f p) (closure (glaeserBadImage f i) ∩ closure (Set.range f))) :
    p ∈ glaeserIter f (i + 2) := by
  rw [glaeserIter_succ, mem_glaeserStep_iff]
  refine ⟨hp, fun U hU => ?_⟩
  have hp_prev : p ∈ glaeserStep f (glaeserIter f i) := hp
  rw [mem_glaeserStep_iff] at hp_prev
  have h1 : f '' (U ∩ glaeserIter f i) ∈ nhdsWithin (f p) (closure (Set.range f)) :=
    hp_prev.2 U hU
  have h2 := halong U hU
  rw [mem_nhdsWithin] at h1 h2 ⊢
  obtain ⟨W₁, hW₁_open, hfpW₁, hW₁_sub⟩ := h1
  obtain ⟨W₂, hW₂_open, hfpW₂, hW₂_sub⟩ := h2
  refine ⟨W₁ ∩ W₂, hW₁_open.inter hW₂_open, ⟨hfpW₁, hfpW₂⟩, ?_⟩
  rintro y ⟨⟨hyW₁, hyW₂⟩, hyL⟩
  by_cases hyZ : y ∈ closure (glaeserBadImage f i)
  · exact hW₂_sub ⟨hyW₂, hyZ, hyL⟩
  · obtain ⟨q, ⟨hqU, hqPi⟩, rfl⟩ := hW₁_sub ⟨hyW₁, hyL⟩
    have hqPi1 : q ∈ glaeserIter f (i + 1) := by
      by_contra hq_not
      exact hyZ (subset_closure ⟨q, ⟨hqPi, hq_not⟩, rfl⟩)
    exact ⟨q, ⟨hqU, hqPi1⟩, rfl⟩

/-- Off `closure (B_i)`, every point of `P_{i+1}` survives to `P_{i+2}` unconditionally. -/
theorem glaeserBadImage_succ_subset_closure (f : P → X) (i : ℕ) :
    glaeserBadImage f (i + 1) ⊆ closure (glaeserBadImage f i) := by
  rintro y ⟨p, ⟨hp1, hp2⟩, rfl⟩
  by_contra hnot
  apply hp2
  apply mem_glaeserIter_succ_of_open_along_bad_closure f i hp1
  intro U _
  rw [mem_nhdsWithin]
  refine ⟨(closure (glaeserBadImage f i))ᶜ, isClosed_closure.isOpen_compl, hnot, ?_⟩
  rintro z ⟨hz_compl, hzZ, -⟩
  exact absurd hzZ hz_compl

/-- Abstract dimension-drop stabilization (`STABLE-CORE.md`, "Dimension check"):
given a `ℕ`-valued dimension function `dim` on subsets of `X` such that `B_0 ≠ ∅ → dim B_0 < d`
and `B_i ≠ ∅ → B_{i+1} ≠ ∅ → dim B_{i+1} < dim B_i` (supplied in the semialgebraic case by
Hardt triviality), Glaeser refinement stabilizes by step `d`: `P_d = P_{d+1} = M`. -/
theorem glaeserIter_stabilizes_of_dim_drop (f : P → X) (d : ℕ) (dim : Set X → ℕ)
    (h0 : (glaeserBadImage f 0).Nonempty → dim (glaeserBadImage f 0) < d)
    (hdrop : ∀ i, (glaeserBadImage f i).Nonempty → (glaeserBadImage f (i + 1)).Nonempty →
      dim (glaeserBadImage f (i + 1)) < dim (glaeserBadImage f i)) :
    glaeserIter f (d + 1) = glaeserIter f d ∧ stableCore f = glaeserIter f d := by
  have hbound : ∀ i, (glaeserBadImage f i).Nonempty → dim (glaeserBadImage f i) + i < d := by
    intro i
    induction i with
    | zero =>
      intro hne
      simpa using h0 hne
    | succ k ih =>
      intro hne_succ
      have hne_k : (glaeserBadImage f k).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have hperm := (glaeserBadImage_empty_permanent f hempty).1 (k + 1) (Nat.le_succ k)
        exact hne_succ.ne_empty hperm
      have h1 := ih hne_k
      have h2 := hdrop k hne_k hne_succ
      omega
  have hBd : glaeserBadImage f d = ∅ := by
    by_contra hne
    have hlt := hbound d (Set.ne_empty_iff_nonempty.mp hne)
    omega
  have hstab := (glaeserBadImage_eq_empty_iff f d).mp hBd
  exact ⟨hstab, stableCore_eq_glaeserIter_of_stabilized f hstab⟩

end DimensionCheck

section StableComponents

variable {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]

/-- The subset of `P` corresponding to a connected component `c` of `stableCore f`. -/
def stableComponentSet (f : P → X) (c : ConnectedComponents (stableCore f)) : Set P :=
  Subtype.val '' (ConnectedComponents.mk ⁻¹' {c})

lemma stableComponentSet_subset_stableCore (f : P → X)
    (c : ConnectedComponents (stableCore f)) :
    stableComponentSet f c ⊆ stableCore f := by
  rintro p ⟨⟨q, hq⟩, -, rfl⟩
  exact hq

lemma stableComponentSet_nonempty (f : P → X)
    (c : ConnectedComponents (stableCore f)) :
    (stableComponentSet f c).Nonempty := by
  obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe c
  exact ⟨x.1, x, hx, rfl⟩

lemma isConnected_stableComponentSet (f : P → X)
    (c : ConnectedComponents (stableCore f)) :
    IsConnected (stableComponentSet f c) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  have hEq : (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} : Set (stableCore f)) =
      connectedComponent x := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ConnectedComponents.coe_eq_coe'
  unfold stableComponentSet
  rw [hEq]
  exact isConnected_connectedComponent.image Subtype.val continuous_subtypeVal.continuousOn

lemma iUnion_stableComponentSet (f : P → X) :
    (⋃ c : ConnectedComponents (stableCore f), stableComponentSet f c) = stableCore f := by
  ext p
  simp only [Set.mem_iUnion, stableComponentSet, Set.mem_image, Set.mem_preimage,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, ⟨q, hq⟩, -, rfl⟩
    exact hq
  · intro hp
    exact ⟨ConnectedComponents.mk ⟨p, hp⟩, ⟨p, hp⟩, rfl, rfl⟩

lemma stableComponentSet_disjoint_of_ne (f : P → X)
    {c₁ c₂ : ConnectedComponents (stableCore f)} (hne : c₁ ≠ c₂) :
    Disjoint (stableComponentSet f c₁) (stableComponentSet f c₂) := by
  rw [Set.disjoint_left]
  rintro p ⟨⟨q₁, hq₁⟩, h1, rfl⟩ ⟨⟨q₂, hq₂⟩, h2, hqeq⟩
  have hsub : (⟨q₁, hq₁⟩ : stableCore f) = ⟨q₂, hq₂⟩ := Subtype.ext hqeq.symm
  rw [← hsub] at h2
  exact hne (h1.symm.trans h2)

/-- Any connected subset of `stableCore f` lies in a unique connected component of `stableCore f`. -/
lemma connected_subset_stableCore_subset_component (f : P → X) {A : Set P}
    (hA_conn : IsConnected A) (hA_sub : A ⊆ stableCore f) :
    ∃! c : ConnectedComponents (stableCore f), A ⊆ stableComponentSet f c := by
  obtain ⟨p₀, hp₀⟩ := hA_conn.nonempty
  let x₀ : stableCore f := ⟨p₀, hA_sub hp₀⟩
  let c : ConnectedComponents (stableCore f) := ConnectedComponents.mk x₀
  refine ⟨c, ?_, fun c₂ hc₂ => ?_⟩
  · have hA_pre : IsPreconnected (Subtype.val ⁻¹' A : Set (stableCore f)) := by
      have him : Subtype.val '' (Subtype.val ⁻¹' A : Set (stableCore f)) = A :=
        Set.image_preimage_eq_iff.mpr (by simpa using hA_sub)
      exact (Topology.IsInducing.subtypeVal.isPreconnected_image (s := Subtype.val ⁻¹' A)).mp
        (him.symm ▸ hA_conn.isPreconnected)
    intro p hpA
    have hmem : (⟨p, hA_sub hpA⟩ : stableCore f) ∈ connectedComponent x₀ :=
      hA_pre.subset_connectedComponent hp₀ hpA
    exact ⟨⟨p, hA_sub hpA⟩, ConnectedComponents.coe_eq_coe'.mpr hmem, rfl⟩
  · by_contra hne
    exact Set.disjoint_left.mp (stableComponentSet_disjoint_of_ne f hne)
      (hc₂ hp₀) ⟨x₀, rfl, rfl⟩

/-- If `f '' stableCore f` is dense in `closure (Set.range f)` (for instance whenever
`f '' robustLocus f` is dense in `L`, as in `INTRINSIC.md` Theorem 1) and `stableCore f`
has finitely many connected components, then their closed outputs cover `L`. -/
theorem stableCore_closed_outputs_cover (f : P → X)
    [Finite (ConnectedComponents (stableCore f))]
    (hdense : closure (f '' stableCore f) = closure (Set.range f)) :
    (⋃ c : ConnectedComponents (stableCore f),
      closure (f '' stableComponentSet f c)) = closure (Set.range f) := by
  rw [← closure_iUnion_of_finite, ← Set.image_iUnion, iUnion_stableComponentSet, hdense]

lemma dense_stableCore_of_dense_robustLocus (f : P → X)
    (hdense : closure (f '' robustLocus f) = closure (Set.range f)) :
    closure (f '' stableCore f) = closure (Set.range f) := by
  apply Set.Subset.antisymm
  · exact closure_minimal ((Set.image_subset_range f _).trans subset_closure) isClosed_closure
  · rw [← hdense]
    exact closure_mono (Set.image_mono (robustLocus_subset_stableCore f))

end StableComponents

end StructureCompetition
