module

public import StructureCompetition.MatrixPolynomial.BlockWords

@[expose] public section

open scoped Topology Matrix.Norms.L2Operator
open Filter

namespace StructureCompetition.MatrixPolynomial


/-! MATRIX-POLYNOMIAL §5, independent ordered blocks with variable
dimensions, potentially different polynomials, and the maximum metric. -/

variable {ι : Type*} [Fintype ι]

noncomputable def blockInteriorCount (n τ : ℕ) : ℕ :=
  if τ ≤ 2 then 0 else Nat.choose (n + τ - 3) n

/-- Both thresholds for the actual product map with its own connected
components. The subtracted count ignores words using either endpoint
in any block, including when there is only one letter. -/
theorem block_error_curves (𝕜 : Type*) [RCLike 𝕜] (d : ι → ℕ) (P : ι → OddPosLeadPoly)
    (hd : ∀ i, 1 ≤ d i) {R δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ)
    {j : ℕ} (hj : 1 ≤ j) :
    let τ := fun i => tauBall (P i) R δ hδ
    let k := ∏ i, Nat.choose (d i + τ i - 1) (d i)
    let interiorCount := ∏ i, blockInteriorCount (d i) (τ i)
    (W (blockOutputs 𝕜 d P) (Metric.closedBall 0 R) j ≤ δ ↔ k ≤ j) ∧
    (Nonempty ι → (W (blockOutputs 𝕜 d P) (Metric.sphere 0 R) j ≤ δ ↔
      k - interiorCount ≤ j)) := by
  let τ := fun i => tauBall (P i) R δ hδ
  have ht (i) : 1 ≤ τ i := tauBall_pos (P i) hR hδ
  have bf (i : ι) : Nonempty (BlockWitness
      (compOutputs (𝕜 := 𝕜) (n := d i) (P i)) R δ (MonoWord (d i) (τ i)) edgeWord) :=
    block_witness_exists 𝕜 (P i) (hd i) hR hδ
  let edge := fun i => @edgeWord (d i) (τ i)
  obtain ⟨b⟩ := pi_witness (d := d) (P := P) (𝕜 := 𝕜) (edge := edge)
    hR hδ (fun i => Classical.choice (bf i))
  obtain ⟨hf,hne⟩ := block_components_finite 𝕜 d P
  have hcard := card_block_monoWords d τ ht
  dsimp only
  constructor
  · rw [b.ball_threshold hR hj, hcard]
  · rintro ⟨i⟩
    choose w hw using fun a => edgeWord_nonempty (hd a) (ht a)
    have hwb : ∃ v : ∀ i, MonoWord (d i) (τ i), ∃ a, edge a (v a) := ⟨w,i,hw i⟩
    rw [b.sphere_threshold hwb hj, card_product_boundary edge]
    have hmain := hcard
    rw [Nat.card_pi] at hmain
    rw [hmain]
    have hi (a) : Nat.card {v // ¬edge a v} = blockInteriorCount (d a) (τ a) :=
      interior_word_count _ _ (hd a) (ht a)
    rw [Finset.prod_congr rfl (fun a _ => hi a)]

/-- The strategy family as a function of the chosen locus. Keeping this
extra argument explicit makes specialization to equal loci transparent. -/
noncomputable def locusMenu {X : Type*} [PseudoMetricSpace X] (f : X → X)
    (K : Set X) (j : ℕ) (S : Set X) : ℝ :=
  W (fun c : ConnectedComponents S => f '' (Subtype.val '' (ConnectedComponents.mk ⁻¹' {c}))) K j

theorem block_menu_policy (𝕜 : Type*) [RCLike 𝕜] (d : ι → ℕ) (P : ι → OddPosLeadPoly)
    (K : Set (∀ i, HermitianMat 𝕜 (d i))) (j : ℕ) :
    W_M (blockMap 𝕜 d P) K j = W_R (blockMap 𝕜 d P) K j := by
  let f := blockMap 𝕜 d P
  have he (c : ConnectedComponents (robustLocus f)) :
      Subtype.val '' (ConnectedComponents.mk ⁻¹' {c}) = componentSet f c := by
    ext x
    exact ⟨by rintro ⟨⟨y,hy⟩,hc,rfl⟩; exact ⟨hy,hc⟩,
      by rintro ⟨hx,hc⟩; exact ⟨⟨x,hx⟩,hc,rfl⟩⟩
  change locusMenu f K j (stableCore f) = W_R f K j
  rw [show stableCore f = robustLocus f from (blockMap_loci 𝕜 d P).1]
  simp only [locusMenu,he,W_R]

/-- The ball and sphere formulas expressed through the original robust
and stable menu definitions for the actual product map. -/
theorem block_native_curves [Nonempty ι] (𝕜 : Type*) [RCLike 𝕜]
    (d : ι → ℕ) (P : ι → OddPosLeadPoly) (hd : ∀ i, 1 ≤ d i)
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ) {j : ℕ} (hj : 1 ≤ j) :
    let f := blockMap 𝕜 d P
    let τ := fun i => tauBall (P i) R δ hδ
    let k := ∏ i, Nat.choose (d i + τ i - 1) (d i)
    let kS := k - ∏ i, blockInteriorCount (d i) (τ i)
    (W_R f (Metric.closedBall 0 R) j ≤ δ ↔ k ≤ j) ∧
    (W_R f (Metric.sphere 0 R) j ≤ δ ↔ kS ≤ j) ∧
    (W_M f (Metric.closedBall 0 R) j ≤ δ ↔ k ≤ j) ∧
    (W_M f (Metric.sphere 0 R) j ≤ δ ↔ kS ≤ j) := by
  obtain ⟨hb,hs⟩ := block_error_curves 𝕜 d P hd hR hδ hj
  dsimp only
  rw [block_menu_policy,block_menu_policy]
  exact ⟨hb,hs inferInstance,hb,hs inferInstance⟩

theorem labelled_scalar_channels (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (P : OddPosLeadPoly)
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ) {j : ℕ} (hj : 1 ≤ j) :
    W_R (blockMap 𝕜 (fun _ : Fin n => 1) (fun _ => P)) (Metric.closedBall 0 R) j ≤ δ ↔
      tauBall P R δ hδ ^ n ≤ j := by
  have hb := (block_error_curves 𝕜 (fun _ : Fin n => 1) (fun _ => P)
    (fun _ => le_rfl) hR hδ hj).1
  simp [Nat.add_comm 1] at hb
  exact hb

end StructureCompetition.MatrixPolynomial
