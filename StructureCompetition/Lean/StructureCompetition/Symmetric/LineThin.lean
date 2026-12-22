module

public import StructureCompetition.Symmetric.LineLocus
public import StructureCompetition.Symmetric.RawThinComponents

/-!
# The strict rectangular case of the line presentation

For 2 ≤ m < n the actual robust loci are homeomorphic. The component
bijection preserves exact outputs, hence all closed-output menu errors.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter Matrix

namespace StructureCompetition.RankOneAtom

open HermMat

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}

noncomputable def lineThinHomeomorph (h2 : 2 ≤ m) (hm : m < n) :
    robustLocus (lineMap (𝕜 := 𝕜) (n := n) (m := m)) ≃ₜ robustLocus (effMap 𝕜 n m) :=
  (Homeomorph.setCongr (line_thin_robust_eq h2 hm)).trans
    (lineCollapseHomeomorph (by omega) _ (fun _ h => robust_no_zero h2 hm.le h))

lemma lineThinHomeomorph_val (h2 : 2 ≤ m) (hm : m < n)
    (x : robustLocus (lineMap (𝕜 := 𝕜) (n := n) (m := m))) :
    (lineThinHomeomorph h2 hm x).1 = lineCollapse x.1 := rfl

/-- A homeomorphism gives a bijection of connected components. -/
private noncomputable def lineComponentEquiv {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) :
    ConnectedComponents A ≃ ConnectedComponents B where
  toFun := e.continuous.connectedComponentsMap
  invFun := e.symm.continuous.connectedComponentsMap
  left_inv a := by
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe a
    simp
  right_inv b := by
    obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe b
    simp

theorem line_thin_components (𝕜 : Type*) [RCLike 𝕜] (h2 : 2 ≤ m) (hm : m < n) :
    ∃ e : ConnectedComponents (robustLocus (lineMap (𝕜 := 𝕜) (n := n) (m := m))) ≃
        ConnectedComponents (robustLocus (effMap 𝕜 n m)),
      ∀ c, componentSet lineMap c = lineCollapse ⁻¹' componentSet (effMap 𝕜 n m) (e c) ∧
        lineCollapse '' componentSet lineMap c = componentSet (effMap 𝕜 n m) (e c) ∧
        lineMap '' componentSet lineMap c = effMap 𝕜 n m '' componentSet (effMap 𝕜 n m) (e c) ∧
        lineOutputs 𝕜 n m c = outputs 𝕜 n m (e c) := by
  let e := lineComponentEquiv (lineThinHomeomorph (𝕜 := 𝕜) h2 hm)
  refine ⟨e, fun c => ?_⟩
  have hc : componentSet lineMap c = lineCollapse ⁻¹' componentSet (effMap 𝕜 n m) (e c) := by
    ext x
    constructor
    · rintro ⟨hx,rfl⟩
      exact ⟨(lineThinHomeomorph h2 hm ⟨x,hx⟩).2, rfl⟩
    · rintro ⟨hx,he⟩
      have h : x ∈ robustLocus lineMap := by rw [line_thin_robust_eq h2 hm]; exact hx
      exact ⟨h,e.injective he⟩
  have hi : lineCollapse '' componentSet lineMap c = componentSet (effMap 𝕜 n m) (e c) := by
    rw [hc, Set.image_preimage_eq _ (lineCollapse_surjective (by omega))]
  have hy : lineMap '' componentSet lineMap c = effMap 𝕜 n m '' componentSet (effMap 𝕜 n m) (e c) := by
    change (effMap 𝕜 n m ∘ lineCollapse) '' _ = _
    rw [Set.image_comp,hi]
  exact ⟨hc,hi,hy,congrArg closure hy⟩

theorem line_thin_component_classification (𝕜 : Type*) [RCLike 𝕜] (h2 : 2 ≤ m) (hm : m < n) :
    ∃ e : ConnectedComponents (robustLocus (lineMap (𝕜 := 𝕜) (n := n) (m := m))) ≃
        (Fin m → Bool),
      ∀ c, componentSet lineMap c = lineWordFiber 𝕜 n (e c) ∧
        lineMap '' componentSet lineMap c = stratum 𝕜 n m (weight (e c)) ∧
        lineOutputs 𝕜 n m c = sigLocus 𝕜 n m (weight (e c)) := by
  obtain ⟨f,hf⟩ := line_thin_components 𝕜 h2 hm
  obtain ⟨g,hg⟩ := component_classification 𝕜 h2 hm.le
  refine ⟨f.trans g, fun c => ?_⟩
  rw [(hf c).2.2.1,(hf c).2.2.2, (hf c).1,(hg (f c)).1,wordFiber_image h2 hm.le]
  exact ⟨rfl,rfl,(hg (f c)).2⟩

theorem line_thin_component_count (𝕜 : Type*) [RCLike 𝕜] (h2 : 2 ≤ m) (hm : m < n) :
    Nat.card (ConnectedComponents (robustLocus (lineMap (𝕜 := 𝕜) (n := n) (m := m)))) =
      2 ^ m := by
  obtain ⟨e,-⟩ := line_thin_components 𝕜 h2 hm
  rw [Nat.card_congr e,component_count 𝕜 h2 hm.le]

theorem line_thin_outputs_eq (𝕜 : Type*) [RCLike 𝕜] (h2 : 2 ≤ m) (hm : m < n) :
    Set.range (lineOutputs 𝕜 n m) = Set.range (outputs 𝕜 n m) := by
  obtain ⟨e,he⟩ := line_thin_components 𝕜 h2 hm
  rw [show lineOutputs 𝕜 n m = outputs 𝕜 n m ∘ e from funext fun c => (he c).2.2.2,
    e.surjective.range_comp]

theorem line_thin_outputs_eq_raw (𝕜 : Type*) [RCLike 𝕜] (h2 : 2 ≤ m) (hm : m < n) :
    Set.range (lineOutputs 𝕜 n m) = Set.range (rawOutputs 𝕜 n m) :=
  (line_thin_outputs_eq 𝕜 h2 hm).trans (raw_thin_outputs_eq 𝕜 h2 hm).symm

theorem line_thin_outputs_eq_signatures (𝕜 : Type*) [RCLike 𝕜] (h2 : 2 ≤ m) (hm : m < n) :
    Set.range (lineOutputs 𝕜 n m) = Set.range (sigFamily 𝕜 n m) :=
  (line_thin_outputs_eq_raw 𝕜 h2 hm).trans (raw_thin_outputs_eq_signatures 𝕜 h2 hm)

theorem line_thin_distinct_outputs (𝕜 : Type*) [RCLike 𝕜] (h2 : 2 ≤ m) (hm : m < n) :
    (Set.range (lineOutputs 𝕜 n m)).ncard = m + 1 := by
  rw [line_thin_outputs_eq_raw 𝕜 h2 hm, raw_thin_distinct_outputs 𝕜 h2 hm]

theorem line_thin_errors (h2 : 2 ≤ m) (hm : m < n) (N : RealNorm (HermMat 𝕜 n)) :
    WithNorm.W_inf_norm N (lineOutputs 𝕜 n m) = WithNorm.W_inf_norm N (outputs 𝕜 n m) ∧
      ∀ j, WithNorm.W_norm N (lineOutputs 𝕜 n m) j = WithNorm.W_norm N (outputs 𝕜 n m) j :=
  errors_of_range_eq N (line_thin_outputs_eq 𝕜 h2 hm)

theorem line_thin_schatten (𝕜 : Type*) [RCLike 𝕜] (h2 : 2 ≤ m) (hm : m < n)
    (t : ℝ) (ht : 1 ≤ t) :
    WithNorm.W_inf_norm (schattenNorm 𝕜 n t ht) (lineOutputs 𝕜 n m) ^ t =
      1 - (m : ℝ) / (n : ℝ) ∧
    WithNorm.W_norm (schattenNorm 𝕜 n t ht) (lineOutputs 𝕜 n m) 1 ^ t =
      1 - ((m / 2 : ℕ) : ℝ) / (n : ℝ) := by
  obtain ⟨hi,h⟩ := line_thin_errors h2 hm (schattenNorm 𝕜 n t ht)
  rw [hi,h 1]
  exact component_schatten 𝕜 h2 hm.le t ht

theorem line_thin_schatten_gap (𝕜 : Type*) [RCLike 𝕜] (h2 : 2 ≤ m) (hm : m < n)
    (t : ℝ) (ht : 1 ≤ t) :
    WithNorm.W_inf_norm (schattenNorm 𝕜 n t ht) (lineOutputs 𝕜 n m) <
      WithNorm.W_norm (schattenNorm 𝕜 n t ht) (lineOutputs 𝕜 n m) 1 := by
  obtain ⟨hi,h⟩ := errors_of_range_eq (schattenNorm 𝕜 n t ht) (line_thin_outputs_eq_raw 𝕜 h2 hm)
  rw [hi,h 1]
  exact raw_thin_schatten_gap 𝕜 h2 hm t ht

theorem line_thin_opNorm (𝕜 : Type*) [RCLike 𝕜] (h2 : 2 ≤ m) (hm : m < n) :
    WithNorm.W_inf_norm (opNormHerm 𝕜 n) (lineOutputs 𝕜 n m) = 1 ∧
    WithNorm.W_norm (opNormHerm 𝕜 n) (lineOutputs 𝕜 n m) 1 = 1 := by
  obtain ⟨hi,h⟩ := line_thin_errors h2 hm (opNormHerm 𝕜 n)
  rw [hi,h 1]
  exact component_opNorm 𝕜 h2 hm


end StructureCompetition.RankOneAtom
