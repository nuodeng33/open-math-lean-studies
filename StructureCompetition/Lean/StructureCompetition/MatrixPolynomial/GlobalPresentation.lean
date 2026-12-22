module

public import StructureCompetition.MatrixPolynomial.GlobalLine
public import StructureCompetition.MatrixPolynomial.GlobalStrict

/-! Full-space errors for the two component policies and all continuous
presentations. A presentation with no usable component has error ∞. -/

@[expose] public section

open scoped ENNReal Matrix.Norms.L2Operator

namespace StructureCompetition.MatrixPolynomial

section Policy

variable {X Y Q : Type*} [TopologicalSpace X] [PseudoMetricSpace Y] [TopologicalSpace Q]

/-- Full-space robust error of the actual computation. -/
noncomputable def globalW_R (f : X → Y) (j : ℕ) : ℝ≥0∞ :=
  globalW (fun c => f '' componentSet f c) j

/-- Full-space stable error of the actual computation. -/
noncomputable def globalW_M (f : X → Y) (j : ℕ) : ℝ≥0∞ :=
  globalW (fun c => f '' stableComponentSet f c) j

theorem globalW_M_eq_R (f : X → Y) (he : stableCore f = robustLocus f) (j : ℕ) :
    globalW_M f j = globalW_R f j := by
  let E := fun S : Set X =>
    globalW (fun c : ConnectedComponents S => f '' (Subtype.val '' (ConnectedComponents.mk ⁻¹' {c}))) j
  have hs (c : ConnectedComponents (robustLocus f)) :
      Subtype.val '' (ConnectedComponents.mk ⁻¹' {c}) = componentSet f c := by
    ext x
    exact ⟨by rintro ⟨⟨y,hy⟩,hc,rfl⟩; exact ⟨hy,hc⟩,
      by rintro ⟨hx,hc⟩; exact ⟨⟨x,hx⟩,hc,rfl⟩⟩
  change E (stableCore f) = globalW_R f j
  rw [he]
  simp only [E,hs,globalW_R]

/-- No local openness of q is required. The statement works without
any cardinality or density hypothesis on the components upstairs. -/
theorem globalW_M_le_comp (f : X → Y) {q : Q → X}
    (hq : Continuous q) (hs : Function.Surjective q) (j : ℕ) :
    globalW_M f j ≤ globalW_R (f ∘ q) j ∧ globalW_M f j ≤ globalW_M (f ∘ q) j := by
  constructor
  · apply globalW_le_of_domination _ _ (fun c => (componentSet_nonempty (f ∘ q) c).image _)
    intro c
    obtain ⟨d,hcd,-⟩ := robustComponent_maps_into_stableCore f hq hs c
    refine ⟨d,closure_mono ?_⟩
    dsimp only
    rw [Set.image_comp]
    exact Set.image_mono hcd
  · apply globalW_le_of_domination _ _ (fun c => (stableComponentSet_nonempty (f ∘ q) c).image _)
    intro c
    obtain ⟨d,hcd,-⟩ := stableComponent_maps_into f hq hs c
    refine ⟨d,closure_mono ?_⟩
    dsimp only
    rw [Set.image_comp]
    exact Set.image_mono hcd

end Policy

universe u

variable {𝕜 : Type u} [RCLike 𝕜] {n j : ℕ} {δ : ℝ}

/-- One identity presentation realizes both optima simultaneously at all budgets. -/
theorem global_presentation_minimality (P : OddPosLeadPoly)
    {Q : Type*} [TopologicalSpace Q] {q : Q → HermitianMat 𝕜 n}
    (hq : Continuous q) (hs : Function.Surjective q) :
    let f := matPoly (𝕜 := 𝕜) (n := n) P
    ∀ j, globalW_R f j = globalW_M f j ∧
      globalW_R f j ≤ globalW_R (f ∘ q) j ∧ globalW_R f j ≤ globalW_M (f ∘ q) j := by
  intro f j
  have he : globalW_M f j = globalW_R f j :=
    globalW_M_eq_R f (stableCore_matPoly_eq_robustLocus P) j
  exact ⟨he.symm,he ▸ globalW_M_le_comp f hq hs j⟩

/-- Actual full-space values across continuous surjective presentations
with domain in the same universe as the data. The preceding comparison
itself is universe-polymorphic in the new domain. -/
def presentationErrors (f : HermitianMat 𝕜 n → HermitianMat 𝕜 n) (j : ℕ)
    (E : ∀ {Q : Type u} [TopologicalSpace Q], (Q → HermitianMat 𝕜 n) → ℕ → ℝ≥0∞) :
    Set ℝ≥0∞ :=
  {e | ∃ (Q : Type u) (_ : TopologicalSpace Q) (q : Q → HermitianMat 𝕜 n),
    Continuous q ∧ Function.Surjective q ∧ E (f ∘ q) j = e}

/-- Simultaneous attained minima, including the case in which all values are infinite. -/
theorem global_presentation_isLeast (P : OddPosLeadPoly) (j : ℕ) :
    let f := matPoly (𝕜 := 𝕜) (n := n) P
    IsLeast (presentationErrors f j globalW_R) (globalW_R f j) ∧
    IsLeast (presentationErrors f j globalW_M) (globalW_R f j) := by
  intro f
  constructor
  · refine ⟨⟨_,inferInstance,id,continuous_id,Function.surjective_id,rfl⟩,?_⟩
    rintro _ ⟨Q,inst,q,hq,hs,rfl⟩
    exact (global_presentation_minimality P hq hs j).2.1
  · refine ⟨⟨_,inferInstance,id,continuous_id,Function.surjective_id,
      globalW_M_eq_R f (stableCore_matPoly_eq_robustLocus P) j⟩,?_⟩
    rintro _ ⟨Q,inst,q,hq,hs,rfl⟩
    exact (global_presentation_minimality P hq hs j).2.2

/-- Equation (4) in both native policies and in either presentation minimum. -/
theorem global_native_curves (P : OddPosLeadPoly) (hδ : 0 ≤ δ) (hj : 1 ≤ j) :
    let f := matPoly (𝕜 := 𝕜) (n := n) P
    let k := Nat.choose (n + tauGlobal P δ hδ - 1) n
    (globalW_R f j ≤ ENNReal.ofReal δ ↔ k ≤ j) ∧
    (globalW_M f j ≤ ENNReal.ofReal δ ↔ k ≤ j) ∧
    (sInf (presentationErrors f j globalW_R) ≤ ENNReal.ofReal δ ↔ k ≤ j) ∧
    (sInf (presentationErrors f j globalW_M) ≤ ENNReal.ofReal δ ↔ k ≤ j) := by
  intro f k
  obtain ⟨hr,hm⟩ := global_presentation_isLeast (𝕜 := 𝕜) (n := n) P j
  rw [hr.csInf_eq, hm.csInf_eq, globalW_M_eq_R f (stableCore_matPoly_eq_robustLocus P) j]
  have h : globalW_R f j ≤ ENNReal.ofReal δ ↔ k ≤ j := globalW_le_iff P hδ hj
  exact ⟨h,h,h,h⟩

end StructureCompetition.MatrixPolynomial
