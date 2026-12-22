module

public import StructureCompetition.MatrixPolynomial.LeadingSignCounts

/-!
# Leading sign and continuous presentations

The identity presentation minimizes both policies simultaneously.
The extended full-space comparison also applies when the upstairs
representation admits no nonempty menu.
-/

@[expose] public section

open scoped ENNReal Matrix.Norms.L2Operator

namespace StructureCompetition.MatrixPolynomial.OddRealPoly

open Set

universe u
variable {𝕜 : Type u} [RCLike 𝕜] {n j : ℕ} (P : OddRealPoly)

theorem native_policy (K : Set (HermitianMat 𝕜 n)) (j : ℕ) :
    W_M P.evaluate K j = W_R P.evaluate K j ∧
      W_inf_M P.evaluate K = W_inf_R P.evaluate K := by
  let f := P.evaluate (𝕜 := 𝕜) (n := n)
  have he (c : ConnectedComponents (robustLocus f)) :
      Subtype.val '' (ConnectedComponents.mk ⁻¹' {c}) = componentSet f c := by
    ext A
    exact ⟨by rintro ⟨⟨Y,hY⟩,hc,rfl⟩; exact ⟨hY,hc⟩,
      by rintro ⟨hA,hc⟩; exact ⟨⟨A,hA⟩,hc,rfl⟩⟩
  unfold W_M W_inf_M stableComponentSet
  rw [P.stable_evaluate]
  change W (fun c : ConnectedComponents (robustLocus f) =>
    f '' (Subtype.val '' (ConnectedComponents.mk ⁻¹' {c}))) K j = W_R f K j ∧
    W_inf (fun c : ConnectedComponents (robustLocus f) =>
      f '' (Subtype.val '' (ConnectedComponents.mk ⁻¹' {c}))) K = W_inf_R f K
  simp only [he,W_R,W_inf_R,and_self]

/-- The stable and robust component spaces downstairs are nonempty. -/
theorem usable :
    Nonempty (ConnectedComponents (stableCore (P.evaluate (𝕜 := 𝕜) (n := n)))) ∧
    Nonempty (ConnectedComponents (robustLocus (P.evaluate (𝕜 := 𝕜) (n := n)))) := by
  rw [P.stable_evaluate,P.robust_evaluate,and_self]
  exact nonempty_connectedComponents_matPoly P.positive

theorem compact_minimality {Q : Type*} [TopologicalSpace Q] {q : Q → HermitianMat 𝕜 n}
    (hq : Continuous q) (hs : Function.Surjective q) {K : Set (HermitianMat 𝕜 n)}
    (hK : IsCompact K) (hne : K.Nonempty) (hj : 1 ≤ j) :
    let f := P.evaluate (𝕜 := 𝕜) (n := n)
    (Nonempty (ConnectedComponents (robustLocus (f ∘ q))) → W_R f K j ≤ W_R (f ∘ q) K j) ∧
    (Nonempty (ConnectedComponents (stableCore (f ∘ q))) → W_R f K j ≤ W_M (f ∘ q) K j) := by
  dsimp only
  have := (P.usable (𝕜 := 𝕜) (n := n)).1
  rw [← (P.native_policy K j).1]
  exact ⟨fun _ => W_M_le_W_R_comp _ hq hs hK hne hj,fun _ => W_M_le_W_M_comp _ hq hs hK hne hj⟩

theorem global_minimality {Q : Type*} [TopologicalSpace Q] {q : Q → HermitianMat 𝕜 n}
    (hq : Continuous q) (hs : Function.Surjective q) (j : ℕ) :
    let f := P.evaluate (𝕜 := 𝕜) (n := n)
    globalW_R f j ≤ globalW_R (f ∘ q) j ∧ globalW_R f j ≤ globalW_M (f ∘ q) j := by
  intro f
  have he : globalW_M f j = globalW_R f j := globalW_M_eq_R f P.stable_evaluate j
  exact he ▸ globalW_M_le_comp f hq hs j

theorem global_minima (j : ℕ) :
    let f := P.evaluate (𝕜 := 𝕜) (n := n)
    IsLeast (presentationErrors f j globalW_R) (globalW_R f j) ∧
    IsLeast (presentationErrors f j globalW_M) (globalW_R f j) := by
  intro f
  constructor
  · refine ⟨⟨_,inferInstance,id,continuous_id,Function.surjective_id,rfl⟩,?_⟩
    rintro _ ⟨Q,inst,q,hq,hs,rfl⟩
    exact (P.global_minimality hq hs j).1
  · refine ⟨⟨_,inferInstance,id,continuous_id,Function.surjective_id,
      globalW_M_eq_R f P.stable_evaluate j⟩,?_⟩
    rintro _ ⟨Q,inst,q,hq,hs,rfl⟩
    exact (P.global_minimality hq hs j).2

/-- Formula (1) is also a lower bound for every literal closed cover
upstairs, whether or not the upstairs components form a finite family. -/
theorem any_global_cover {Q : Type*} [TopologicalSpace Q] {q : Q → HermitianMat 𝕜 n}
    (hq : Continuous q) (hs : Function.Surjective q)
    (hT : j ∈ globalCoverSizes (P.evaluate ∘ q)) : Nat.choose (n+P.tau-1) n ≤ j := by
  obtain ⟨T,rfl,hcover⟩ := hT
  let f := P.evaluate ∘ q
  obtain ⟨c,hc,_⟩ := Set.mem_iUnion₂.mp (hcover (mem_univ 0))
  have hne : T.Nonempty := ⟨c,hc⟩
  have he : globalW_R f T.card ≤ ENNReal.ofReal 0 := by
    refine iInf_le_of_le (⟨T,hne,le_rfl⟩ : GlobalMenu (ConnectedComponents (robustLocus f)) T.card) ?_
    apply (globalMenuErr_le_iff _ _ le_rfl).mpr
    intro x
    obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hcover (mem_univ x))
    exact ⟨i,hi,(Metric.infDist_zero_of_mem hx).le⟩
  exact (P.global_curve (𝕜 := 𝕜) (δ := 0) le_rfl (Finset.card_pos.mpr hne)).mp
    ((P.global_minimality hq hs _).1.trans he)

end StructureCompetition.MatrixPolynomial.OddRealPoly
