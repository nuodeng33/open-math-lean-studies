module

public import StructureCompetition.CubicMenus.LimitBound
public import StructureCompetition.CubicMenus.LimitRadial
public import StructureCompetition.Symmetric.RawThinNativeSummary

/-!
# Zero cuts and the square signature model (CUBIC-MENUS §2)

The target in both models carries the very same Schatten metric. In the
square model the relevant policy uses robust components. Its stable core
can pool these signatures, as expressed by the last theorem.
-/

@[expose] public section

namespace StructureCompetition.CubicMenus

open MatrixPolynomial
open scoped Matrix.Norms.Elementwise
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {t : ℝ}

/-- Reversal identifies the positive and negative multiplicities with
the counts used in the original signed-atom model. -/
theorem cut_zero_iff_sigFamily (p : Fin (n+1)) (Y : HermitianMat 𝕜 n) :
    Y ∈ cut 0 p ↔ (⟨Y.val, Y.property⟩ : HermMat 𝕜 n) ∈ sigFamily 𝕜 n n p := by
  let X : HermMat 𝕜 n := ⟨Y.val, Y.property⟩
  have hp : HermMat.posIndex X = (hiSlots 0 Y.sortedEig).card := by
    apply Finset.card_equiv Fin.revPerm
    intro i
    simp [X, eigDesc_eq_sortedEig_rev, hiSlots]
  have hm : HermMat.negIndex X = (loSlots 0 Y.sortedEig).card := by
    apply Finset.card_equiv Fin.revPerm
    intro i
    simp [X, eigDesc_eq_sortedEig_rev, loSlots]
  change CutFits n _ _ p ↔ HermMat.posIndex X ≤ p.val ∧ HermMat.negIndex X ≤ n-p.val
  rw [hp, hm]
  rfl

/-- Equality of the actual sets in the same metric space. -/
theorem normCut_zero_eq_sigFamily (𝕜 : Type*) [RCLike 𝕜] (ht : 1 ≤ t) (p : Fin (n+1)) :
    normCut (𝕜 := 𝕜) ht 0 p =
      WithNorm.ofX (StructureCompetition.schattenNorm 𝕜 n t ht) '' sigFamily 𝕜 n n p := by
  ext x
  obtain ⟨Y, rfl⟩ := (schattenEquiv 𝕜 n ht).surjective x
  rw [mem_normCut, schattenEquiv_apply, (WithNorm.ofX _).injective.mem_set_image]
  exact cut_zero_iff_sigFamily p Y

/-- The effective square map of SYMMETRIC, with m=n and the Schatten
norm imposed on the target before computing the two loci. -/
noncomputable def squareEffective (ht : 1 ≤ t) :
    (Fin n → RankOneAtom 𝕜 n) → Schatten 𝕜 n ht :=
  WithNorm.ofX (StructureCompetition.schattenNorm 𝕜 n t ht) ∘ RankOneAtom.effMap 𝕜 n n

/-- The original signature components, without imposing a test domain.
No equivalence between the two parameter spaces is used. -/
theorem normCut_zero_eq_squareEffective (ht : 1 ≤ t) (hn : 2 ≤ n)
    (K : Set (Schatten 𝕜 n ht)) (j : ℕ) :
    W (normCut ht 0) K j = W_R (squareEffective ht) K j := by
  let N := StructureCompetition.schattenNorm 𝕜 n t ht
  let e := RankOneAtom.normHomeomorph N
  obtain ⟨f, hf, he⟩ := RankOneAtom.output_signature 𝕜 hn le_rfl
  have hr : Set.range (fun c => e '' RankOneAtom.outputs 𝕜 n n c) =
      Set.range (normCut (𝕜 := 𝕜) (n := n) ht 0) := by
    have h (c) : e '' RankOneAtom.outputs 𝕜 n n c = normCut ht 0 (f c) := by
      rw [he, normCut_zero_eq_sigFamily]
      rfl
    exact (congrArg Set.range (funext h)).trans (hf.range_comp (normCut ht 0))
  have hW := (RankOneAtom.menu_errors_of_range_eq hr K).2 j
  exact hW.symm.trans
    ((RankOneAtom.robust_errors_post_homeomorph e (RankOneAtom.effMap 𝕜 n n) K).2 j).symm

/-- Square signatures on the unit sphere have a strict error precisely
through menu size n. -/
theorem squareEffective_sphere_threshold (𝕜 : Type*) [RCLike 𝕜] (ht : 1 ≤ t)
    (hn : 2 ≤ n) {j : ℕ} (hj : 1 ≤ j) :
    let f := squareEffective (𝕜 := 𝕜) (n := n) ht
    let K := Metric.sphere (0 : Schatten 𝕜 n ht) 1
    (0 < W_R f K j ↔ j ≤ n) ∧ (W_R f K j = 0 ↔ n < j) :=
  (RankOneAtom.effective_native_square_threshold hn
    (StructureCompetition.schattenNorm 𝕜 n t ht) hj).2

theorem squareEffective_sphere_one (𝕜 : Type*) [RCLike 𝕜] (ht : 1 ≤ t) (hn : 2 ≤ n) :
    W_R (squareEffective (𝕜 := 𝕜) (n := n) ht) (Metric.sphere 0 1) 1 ^ t =
      1 - ((n / 2 : ℕ) : ℝ) / (n : ℝ) := by
  have h := (RankOneAtom.effective_native_schatten 𝕜 hn (show 1 ≤ n by omega) t ht).2
  simpa only [squareEffective, ite_eq_left (le_refl n), ite_eq_right (show n ≠ 1 by omega)] using h

/-- The value on any compact intermediate test set equals the sphere
value, including the unit ball. -/
theorem squareEffective_eq_sphere (ht : 1 ≤ t) (hn : 2 ≤ n) {K : Set (Schatten 𝕜 n ht)}
    (hK : IsCompact K) (hSK : Metric.sphere 0 1 ⊆ K) (hKB : K ⊆ Metric.closedBall 0 1)
    (j : ℕ) :
    W_R (squareEffective ht) K j =
      W_R (squareEffective (𝕜 := 𝕜) (n := n) ht) (Metric.sphere 0 1) j := by
  rw [← normCut_zero_eq_squareEffective ht hn, ← normCut_zero_eq_squareEffective ht hn]
  exact W_normCut_eq_sphere ht le_rfl (by omega) hK hSK hKB j

lemma W_zero_of_full_outputs {ι X : Type*} [Nonempty ι] [PseudoMetricSpace X]
    (S : ι → Set X) (hs : ∀ i, S i = Set.univ) {K : Set X} (hne : K.Nonempty)
    {j : ℕ} (hj : 1 ≤ j) : W S K j = 0 := by
  rw [RankOneAtom.identical_menu_errors S Set.univ K hs j hj]
  unfold W_inf globalClosure
  simp only [hs, Set.iUnion_const, closure_univ]
  apply le_antisymm (csSup_le (hne.image _) ?_) (Real.sSup_nonneg ?_)
  · rintro _ ⟨x, _, rfl⟩
    exact (Metric.infDist_zero_of_mem (Set.mem_univ x)).le
  · rintro _ ⟨x, _, rfl⟩
    exact Metric.infDist_nonneg

/-- The square stable core pools all signatures. Its error is zero on
any nonempty test set, even below the robust threshold. -/
theorem squareEffective_stable_zero (ht : 1 ≤ t) (hn : 2 ≤ n)
    {K : Set (Schatten 𝕜 n ht)} (hne : K.Nonempty) {j : ℕ} (hj : 1 ≤ j) :
    W_M (squareEffective ht) K j = 0 := by
  let e := RankOneAtom.normHomeomorph (StructureCompetition.schattenNorm 𝕜 n t ht)
  let f := RankOneAtom.effMap 𝕜 n n
  have := (RankOneAtom.stableCore_component 𝕜 hn n).1
  have h (c) : e '' closure (f '' stableComponentSet f c) = Set.univ := by
    unfold f
    rw [RankOneAtom.stableCore_unique_set hn, RankOneAtom.stableCore_closed_image hn,
      RankOneAtom.rankLocus_univ le_rfl, Set.image_univ, e.surjective.range_eq]
  exact ((RankOneAtom.stable_errors_post_homeomorph e f K).2 j).trans
    (W_zero_of_full_outputs _ h hne hj)

end StructureCompetition.CubicMenus
