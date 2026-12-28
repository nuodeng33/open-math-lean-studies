module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import StructureCompetition.Presentation
public import StructureCompetition.StableCore
public import StructureCompetition.NormRobustness
public import StructureCompetition.MatrixPolynomial.OperatorNorm
public import StructureCompetition.MatrixPolynomial.SharpDegreeBound

@[expose] public section

/-!
# Flagship Main Theorem for Matrix Polynomials (§2, Eq. (1))

Assembles the full structure-competition theory for `A ↦ P(A)` on `HermitianMat 𝕜 n`
(`𝕜 = ℝ` or `𝕜 = ℂ`):

1. **Real vector-space & norm-equivalence infrastructure** via `hermitianSubmodule 𝕜 n`
   (avoiding any `MetricSpace` diamond on `HermitianMat 𝕜 n`), allowing any real norm
   `N : RealNorm (hermitianSubmodule 𝕜 n)` via P0's `WithNorm N`.
2. **Threshold radius** `R₀ > 0` such that for all `R ≥ R₀`, `tauBall P R 0 le_rfl = P.tau`.
3. **Exact global strategy count** `K(n, τ) = Nat.choose (n + P.tau - 1) n` on `Set.univ`.
4. **Flagship Main Theorem (Eq. (1))**: for any `n : ℕ`, any `R > 0` with
   `tauBall P R 0 le_rfl = P.tau`, and any real norm `N` on `hermitianSubmodule 𝕜 n`:
   - `W_∞ = 0`,
   - `W_j > 0` for `1 ≤ j < Nat.choose (n + P.tau - 1) n`,
   - `W_j = 0` for `j ≥ Nat.choose (n + P.tau - 1) n`.
5. **Unconditional presentation minimality**: `stableCore (matPoly P) = robustLocus (matPoly P)`,
   and for EVERY continuous surjection `q : Q → HermitianMat 𝕜 n` (no `IsOpenMap` assumption),
   `W_R (matPoly P) K j ≤ W_R (matPoly P ∘ q) K j` and
   `W_R (matPoly P) K j ≤ W_M (matPoly P ∘ q) K j` for all `j ≥ 1`, with strict positivity
   for all `1 ≤ j < Nat.choose (n + P.tau - 1) n`.
6. **Sharp odd-degree bound**:
   `Nat.choose (n + P.tau - 1) n ≤ Nat.choose (n + (P.p.natDegree - 1) / 2) n`,
   attained for every odd degree `D = 2 * r - 1`.
-/

namespace StructureCompetition.MatrixPolynomial

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator


section HermitianSubmodule

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- `HermitianMat 𝕜 n` viewed as a real submodule of `Matrix (Fin n) (Fin n) 𝕜`.
Keeping this separate from `HermitianMat 𝕜 n` avoids any `MetricSpace` instance diamond
while providing canonical `NormedAddCommGroup`, `NormedSpace ℝ`, and `FiniteDimensional ℝ`
instances for arbitrary-norm statements. -/
def hermitianSubmodule (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    Submodule ℝ (Matrix (Fin n) (Fin n) 𝕜) where
  carrier := {A : Matrix (Fin n) (Fin n) 𝕜 | A.IsHermitian}
  add_mem' ha hb := Matrix.IsHermitian.add ha hb
  zero_mem' := Matrix.isHermitian_zero
  smul_mem' r A hA := by
    change (r • A).IsHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq, star_trivial]

noncomputable instance instNormedSpaceRealHermitianSubmodule {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} :
    NormedSpace ℝ (hermitianSubmodule 𝕜 n) where
  norm_smul_le r A := by
    change ‖r • A.1‖ ≤ ‖r‖ * ‖A.1‖
    have hsmul : r • A.1 = (r : 𝕜) • A.1 := by
      ext i j
      simp [RCLike.real_smul_eq_coe_mul]
    rw [hsmul, norm_smul, RCLike.norm_ofReal, Real.norm_eq_abs]

/-- The canonical isometry `HermitianMat 𝕜 n ≃ᵢ hermitianSubmodule 𝕜 n`. -/
def toHermitianSubmodule : HermitianMat 𝕜 n ≃ᵢ hermitianSubmodule 𝕜 n where
  toFun A := ⟨A.1, A.2⟩
  invFun A := ⟨A.1, A.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := fun _ _ => rfl

/-- Map from `HermitianMat 𝕜 n` into `WithNorm N` for any real norm
`N : RealNorm (hermitianSubmodule 𝕜 n)`. -/
noncomputable def withHermitianNorm (N : RealNorm (hermitianSubmodule 𝕜 n)) :
    HermitianMat 𝕜 n → WithNorm N :=
  fun A => WithNorm.ofX N (toHermitianSubmodule A)

end HermitianSubmodule

section AnyNormComparison

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {ι : Type*} [Nonempty ι]

private lemma W_nonneg_aux {Y : Type*} [PseudoMetricSpace Y] {κ : Type*} [Nonempty κ]
    (S : κ → Set Y) {K : Set Y} (hK : IsCompact K) (hKne : K.Nonempty)
    {j : ℕ} (hj : 1 ≤ j) : 0 ≤ W S K j := by
  apply le_csInf (W_set_nonempty S K hj)
  rintro r ⟨T, hT, -, rfl⟩
  obtain ⟨y, hy⟩ := hKne
  have hbdd : BddAbove (menuPointErr S T hT '' K) :=
    (hK.image (lipschitzWith_menuPointErr S T hT).continuous).bddAbove
  exact le_trans (menuPointErr_nonneg S T hT y) (le_csSup hbdd ⟨y, hy, rfl⟩)

omit [Nonempty ι] in
/-- Under any real norm `N` on a finite-dimensional real normed space `X`, the strategy
error `strategyErr` is bilipschitz-equivalent to the ambient-norm `strategyErr`. -/
lemma strategyErr_withNorm_bounds (N : RealNorm X)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hcomp : ∀ x : X, c * ‖x‖ ≤ N x ∧ N x ≤ C * ‖x‖)
    (S : ι → Set X) (hS_ne : ∀ h, (S h).Nonempty) (h : ι) (x : X) :
    c * strategyErr S h x ≤
      strategyErr (fun i => WithNorm.ofX N '' S i) h (WithNorm.ofX N x) ∧
    strategyErr (fun i => WithNorm.ofX N '' S i) h (WithNorm.ofX N x) ≤
      C * strategyErr S h x := by
  let SN : ι → Set (WithNorm N) := fun i => WithNorm.ofX N '' S i
  have hSN_ne : (SN h).Nonempty := (hS_ne h).image _
  rw [strategyErr_eq_infDist_S, strategyErr_eq_infDist_S]
  constructor
  · rw [Metric.le_infDist hSN_ne]
    rintro _ ⟨y, hy, rfl⟩
    have hdist : c * dist x y ≤ dist (WithNorm.ofX N x) (WithNorm.ofX N y) := by
      rw [dist_eq_norm, WithNorm.dist_eq]
      exact (hcomp (x - y)).1
    exact (mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hy) hc.le).trans hdist
  · rw [← div_le_iff₀' hC]
    rw [Metric.le_infDist (hS_ne h)]
    intro y hy
    rw [div_le_iff₀' hC]
    have hdist : dist (WithNorm.ofX N x) (WithNorm.ofX N y) ≤ C * dist x y := by
      rw [WithNorm.dist_eq, dist_eq_norm]
      exact (hcomp (x - y)).2
    exact (Metric.infDist_le_dist_of_mem (⟨y, hy, rfl⟩ : WithNorm.ofX N y ∈ SN h)).trans hdist

private lemma continuous_ofX_of_le (N : RealNorm X) {C : ℝ} (hC : 0 < C)
    (hupper : ∀ x : X, N x ≤ C * ‖x‖) :
    Continuous (WithNorm.ofX N : X → WithNorm N) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / C, div_pos hε hC, fun y hy => ?_⟩
  rw [WithNorm.dist_eq]
  have h1 : N (WithNorm.toX N (WithNorm.ofX N y) - WithNorm.toX N (WithNorm.ofX N x)) ≤
      C * ‖y - x‖ := hupper (y - x)
  rw [← dist_eq_norm] at h1
  have h2 : C * dist y x < C * (ε / C) := mul_lt_mul_of_pos_left hy hC
  rw [mul_div_cancel₀ _ hC.ne'] at h2
  exact lt_of_le_of_lt h1 h2

/-- Under any real norm `N` on `X`, the `j`-strategy menu error `W` on a compact set `K`
is bilipschitz-equivalent to the ambient-norm `W` on `K`. -/
lemma W_withNorm_bounds (N : RealNorm X)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hcomp : ∀ x : X, c * ‖x‖ ≤ N x ∧ N x ≤ C * ‖x‖)
    (S : ι → Set X) (hS_ne : ∀ h, (S h).Nonempty)
    {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty) {j : ℕ} (hj : 1 ≤ j) :
    c * W S K j ≤ W (fun i => WithNorm.ofX N '' S i) (WithNorm.ofX N '' K) j ∧
    W (fun i => WithNorm.ofX N '' S i) (WithNorm.ofX N '' K) j ≤ C * W S K j := by
  let SN : ι → Set (WithNorm N) := fun i => WithNorm.ofX N '' S i
  let KN : Set (WithNorm N) := WithNorm.ofX N '' K
  have hofX_cont : Continuous (WithNorm.ofX N : X → WithNorm N) :=
    continuous_ofX_of_le N hC (fun x => (hcomp x).2)
  have hKN : IsCompact KN := hK.image hofX_cont
  have hKN_ne : KN.Nonempty := hKne.image _
  have hpt : ∀ (T : Finset ι) (hT : T.Nonempty) (x : X),
      c * menuPointErr S T hT x ≤ menuPointErr SN T hT (WithNorm.ofX N x) ∧
      menuPointErr SN T hT (WithNorm.ofX N x) ≤ C * menuPointErr S T hT x := by
    intro T hT x
    constructor
    · unfold menuPointErr
      exact Finset.le_inf' hT _ fun h hh =>
        (mul_le_mul_of_nonneg_left (Finset.inf'_le (f := fun i => strategyErr S i x) hh) hc.le).trans
          (strategyErr_withNorm_bounds N hc hC hcomp S hS_ne h x).1
    · unfold menuPointErr
      obtain ⟨h, hh, hmin⟩ := Finset.exists_mem_eq_inf' hT (fun i => strategyErr S i x)
      rw [hmin]
      exact (Finset.inf'_le (f := fun i => strategyErr SN i (WithNorm.ofX N x)) hh).trans
        (strategyErr_withNorm_bounds N hc hC hcomp S hS_ne h x).2
  have hmenu : ∀ (T : Finset ι) (hT : T.Nonempty),
      c * menuErr S K T hT ≤ menuErr SN KN T hT ∧
      menuErr SN KN T hT ≤ C * menuErr S K T hT := by
    intro T hT
    constructor
    · rw [← le_div_iff₀' hc]
      rw [menuErr_le_iff S hKne T hT _ hK]
      intro x hx
      rw [le_div_iff₀' hc]
      exact (hpt T hT x).1.trans (menuPointErr_le_menuErr SN hKN T hT ⟨x, hx, rfl⟩)
    · rw [menuErr_le_iff SN hKN_ne T hT _ hKN]
      rintro _ ⟨x, hx, rfl⟩
      exact (hpt T hT x).2.trans
        (mul_le_mul_of_nonneg_left (menuPointErr_le_menuErr S hK T hT hx) hC.le)
  constructor
  · change c * W S K j ≤ W SN KN j
    unfold W
    apply le_csInf (W_set_nonempty SN KN hj)
    rintro r ⟨T, hT, hcard, rfl⟩
    exact (mul_le_mul_of_nonneg_left (W_le_menuErr S hK hKne T hT hcard) hc.le).trans
      (hmenu T hT).1
  · change W SN KN j ≤ C * W S K j
    rw [← div_le_iff₀' hC]
    unfold W
    apply le_csInf (W_set_nonempty S K hj)
    rintro r ⟨T, hT, hcard, rfl⟩
    rw [div_le_iff₀' hC]
    exact (W_le_menuErr SN hKN hKN_ne T hT hcard).trans (hmenu T hT).2

/-- Under any real norm `N` on `X`, `W_inf` on a compact set `K` is zero iff it is zero
in the ambient norm. -/
lemma W_inf_withNorm_eq_zero_of_eq_zero (N : RealNorm X)
    {C : ℝ} (hC : 0 < C)
    (hupper : ∀ x : X, N x ≤ C * ‖x‖)
    (S : ι → Set X) (hS_ne : ∀ h, (S h).Nonempty)
    {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (h0 : W_inf S K = 0) :
    W_inf (fun i => WithNorm.ofX N '' S i) (WithNorm.ofX N '' K) = 0 := by
  let SN : ι → Set (WithNorm N) := fun i => WithNorm.ofX N '' S i
  let KN : Set (WithNorm N) := WithNorm.ofX N '' K
  have hofX_cont : Continuous (WithNorm.ofX N : X → WithNorm N) :=
    continuous_ofX_of_le N hC hupper
  have hKN : IsCompact KN := hK.image hofX_cont
  have hKN_ne : KN.Nonempty := hKne.image _
  have hnonneg : 0 ≤ W_inf SN KN := by
    obtain ⟨y, hy⟩ := hKN_ne
    have hbdd : BddAbove ((fun x => Metric.infDist x (globalClosure SN)) '' KN) :=
      (hKN.image (Metric.lipschitz_infDist_pt (globalClosure SN)).continuous).bddAbove
    exact le_trans Metric.infDist_nonneg (le_csSup hbdd ⟨y, hy, rfl⟩)
  apply le_antisymm _ hnonneg
  apply csSup_le (hKN_ne.image _)
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have hx0 : Metric.infDist x (globalClosure S) = 0 := by
    have hbdd : BddAbove ((fun y => Metric.infDist y (globalClosure S)) '' K) :=
      (hK.image (Metric.lipschitz_infDist_pt (globalClosure S)).continuous).bddAbove
    exact le_antisymm (h0 ▸ le_csSup hbdd ⟨x, hx, rfl⟩) Metric.infDist_nonneg
  have hU_ne : (⋃ h, S h).Nonempty := by
    obtain ⟨h0⟩ := ‹Nonempty ι›
    obtain ⟨y, hy⟩ := hS_ne h0
    exact ⟨y, Set.mem_iUnion.mpr ⟨h0, hy⟩⟩
  have hmem : x ∈ globalClosure S := by
    rw [globalClosure, Metric.mem_closure_iff_infDist_zero hU_ne]
    simpa [globalClosure, Metric.infDist_closure] using hx0
  have hmemN : WithNorm.ofX N x ∈ globalClosure SN := by
    have him : WithNorm.ofX N '' (⋃ h, S h) = ⋃ h, SN h := by
      ext z; simp [SN]
    have hcl := image_closure_subset_closure_image hofX_cont
      (⟨x, hmem, rfl⟩ : WithNorm.ofX N x ∈ WithNorm.ofX N '' closure (⋃ h, S h))
    rwa [him] at hcl
  exact (Metric.infDist_zero_of_mem hmemN).le

end AnyNormComparison

section ThresholdAndGlobalCount

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- Every odd-degree polynomial with positive leading coefficient admits a threshold radius
`R₀ > 0` such that for every `R ≥ R₀`, the zero-tolerance ball cover number `tauBall P R 0`
equals the global scalar cover number `P.tau`. -/
theorem exists_threshold_radius (P : OddPosLeadPoly) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → tauBall P R 0 le_rfl = P.tau := by
  have hτ_pos : 0 < P.tau := P.tau_pos
  obtain ⟨z, _, hz_sep⟩ := greedy_witnesses_univ P.closedRange P.closedRange_covers_univ
  let S_abs : Finset ℝ := Finset.univ.image (fun a : Fin P.tau => |z a|)
  have hS_ne : S_abs.Nonempty := Finset.image_nonempty.mpr ⟨⟨0, hτ_pos⟩, Finset.mem_univ _⟩
  let R₀ : ℝ := 1 + S_abs.max' hS_ne
  have hR₀_pos : 0 < R₀ := by
    have h0 : 0 ≤ S_abs.max' hS_ne :=
      le_trans (abs_nonneg _) (Finset.le_max' S_abs _ (Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hτ_pos⟩)))
    linarith
  refine ⟨R₀, hR₀_pos, fun R hR => ?_⟩
  have hen0 : ∀ k : Fin (P.numExtr + 1),
      (enlargedRanges P 0 le_rfl k).toSet = (P.closedRange k).toSet := fun k => by
    ext x
    exact ((P.closedRange k).mem_enlarge_iff le_rfl).trans (by
      simp only [ClosedInterval.toSet, Set.mem_ofPred_eq, add_zero, sub_zero])
  apply le_antisymm
  · -- tauBall P R 0 ≤ P.tau
    obtain ⟨S, hScard, hScov⟩ := exists_minCover P.closedRange Set.univ P.closedRange_covers_univ
    have hcov' : IsIntervalCover (enlargedRanges P 0 le_rfl) (Set.Icc (-R) R) S := by
      intro x _
      obtain ⟨k, hkS, hxk⟩ := Set.mem_iUnion₂.mp (hScov (Set.mem_univ x))
      exact Set.mem_iUnion₂.mpr ⟨k, hkS, (hen0 k).symm ▸ hxk⟩
    have hle : tauBall P R 0 le_rfl ≤ S.card := Nat.sInf_le ⟨S, rfl, hcov'⟩
    exact hle.trans hScard.le
  · -- P.tau ≤ tauBall P R 0
    have hcov_univ : IsIntervalCover (enlargedRanges P 0 le_rfl) (Set.Icc (-R) R) Finset.univ :=
      (Set.subset_univ _).trans (enlargedRanges_cover_univ P le_rfl)
    obtain ⟨S, hScard, hScov⟩ := exists_minCover (enlargedRanges P 0 le_rfl) (Set.Icc (-R) R) hcov_univ
    have hze : ∀ a : Fin P.tau, z a ∈ Set.Icc (-R) R := fun a => by
      have habs : |z a| ≤ S_abs.max' hS_ne :=
        Finset.le_max' S_abs _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
      have hle : |z a| ≤ R := by linarith
      exact abs_le.mp hle
    have hex : ∀ a : Fin P.tau, ∃ k : S, z a ∈ (P.closedRange k.1).toSet := fun a => by
      obtain ⟨k, hkS, hzk⟩ := Set.mem_iUnion₂.mp (hScov (hze a))
      exact ⟨⟨k, hkS⟩, (hen0 k) ▸ hzk⟩
    choose f hf using hex
    have hinj : Function.Injective f := by
      intro a b hab
      by_contra hne
      have hfb : z b ∈ (P.closedRange (f a).1).toSet := by rw [hab]; exact hf b
      exact hne (hz_sep (f a).1 a b (hf a) hfb)
    have hle := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin, Fintype.card_coe] at hle
    exact hle.trans hScard.le

/-- **Global Exact Strategy Count (§2)**: On all of `HermitianMat 𝕜 n`, the minimum number of
closed component outputs needed to cover `Set.univ` is exactly `Nat.choose (n + P.tau - 1) n`. -/
theorem exact_global_strategy_count (P : OddPosLeadPoly) :
    (∃ T : Finset (ConnectedComponents (robustLocus (matPoly (𝕜 := 𝕜) (n := n) P))),
        T.card = Nat.choose (n + P.tau - 1) n ∧
        Set.univ ⊆ ⋃ c ∈ T, closure (compOutputs (𝕜 := 𝕜) (n := n) P c)) ∧
    (∀ T : Finset (ConnectedComponents (robustLocus (matPoly (𝕜 := 𝕜) (n := n) P))),
        Set.univ ⊆ ⋃ c ∈ T, closure (compOutputs (𝕜 := 𝕜) (n := n) P c) →
        Nat.choose (n + P.tau - 1) n ≤ T.card) := by
  classical
  have : Nonempty (ConnectedComponents (robustLocus (matPoly (𝕜 := 𝕜) (n := n) P))) :=
    nonempty_connectedComponents_matPoly P
  have : Finite (ConnectedComponents (robustLocus (matPoly (𝕜 := 𝕜) (n := n) P))) :=
    finite_connectedComponents_matPoly P
  obtain ⟨R₀, hR₀_pos, htau_eq⟩ := exists_threshold_radius P
  -- Choose R₁ ≥ R₀ strictly exceeding all critical values |P(extrPt j)|
  let critAbs : Finset ℝ := insert R₀ (Finset.univ.image (fun j : Fin P.numExtr => |P.p.eval (P.extrPt j)|))
  let R₁ : ℝ := 1 + critAbs.max' (Finset.insert_nonempty _ _)
  have hR₁_ge : R₀ ≤ R₁ := by
    have := Finset.le_max' critAbs R₀ (Finset.mem_insert_self _ _)
    linarith
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le hR₀_pos hR₁_ge
  have hR₁_tau : tauBall P R₁ 0 le_rfl = P.tau := htau_eq R₁ hR₁_ge
  have hR₁_gt_crit : ∀ j : Fin P.numExtr, |P.p.eval (P.extrPt j)| < R₁ := fun j => by
    have := Finset.le_max' critAbs |P.p.eval (P.extrPt j)|
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    linarith
  have hen0 : ∀ k : Fin (P.numExtr + 1),
      (enlargedRanges P 0 le_rfl k).toSet = (P.closedRange k).toSet := fun k => by
    ext x
    exact ((P.closedRange k).mem_enlarge_iff le_rfl).trans (by
      simp only [ClosedInterval.toSet, Set.mem_ofPred_eq, add_zero, sub_zero])
  constructor
  · -- Upper bound: take the ordered min-cover e on [-R₁, R₁], which automatically covers all of ℝ!
    obtain ⟨e, he_cov, hlo, hhi, _, _, _, _, hfeas⟩ :=
      exists_ordered_minCover_Icc (n := n) P (by linarith : -R₁ ≤ R₁) le_rfl
    have he_cov_univ : ∀ y : ℝ, ∃ a : Fin (tauBall P R₁ 0 le_rfl),
        y ∈ (P.closedRange (e a)).toSet := by
      intro y
      by_cases hy : y ∈ Set.Icc (-R₁) R₁
      · obtain ⟨a, ha⟩ := he_cov y hy
        exact ⟨a, (hen0 (e a)) ▸ ha⟩
      · rcases lt_or_ge y (-R₁) with hlt | hge
        · obtain ⟨a, ha⟩ := he_cov (-R₁) ⟨le_rfl, by linarith⟩
          have ha' : -R₁ ∈ (P.closedRange (e a)).toSet := (hen0 (e a)) ▸ ha
          -- Since -R₁ is strictly below all critical values, (P.closedRange (e a)).lo must be ⊥!
          have hlo_bot : (P.closedRange (e a)).lo = ⊥ := by
            have hle_lo : (P.closedRange (e a)).lo ≤ ((-R₁ : ℝ) : EReal) := ha'.1
            have hk_lt := (e a).2
            unfold OddPosLeadPoly.closedRange at hle_lo ⊢
            split_ifs at hle_lo ⊢ with h0 h1 hlast
            · rfl
            · rfl
            · exfalso
              dsimp only at hle_lo
              rcases min_le_iff.mp hle_lo with hL | hR
              · have hcrit := hR₁_gt_crit ⟨(e a).1 - 1, by omega⟩
                have hle : P.p.eval (P.extrPt ⟨(e a).1 - 1, by omega⟩) ≤ -R₁ := by exact_mod_cast hL
                linarith [(abs_lt.mp hcrit).1]
              · have hcrit := hR₁_gt_crit ⟨(e a).1, hlast⟩
                have hle : P.p.eval (P.extrPt ⟨(e a).1, hlast⟩) ≤ -R₁ := by exact_mod_cast hR
                linarith [(abs_lt.mp hcrit).1]
            · exfalso
              dsimp only at hle_lo
              have hcrit := hR₁_gt_crit ⟨P.numExtr - 1, by omega⟩
              have hle : P.p.eval (P.extrPt ⟨P.numExtr - 1, by omega⟩) ≤ -R₁ := by exact_mod_cast hle_lo
              linarith [(abs_lt.mp hcrit).1]
          refine ⟨a, ?_, ?_⟩
          · rw [hlo_bot]; exact bot_le
          · exact le_trans (by exact_mod_cast hlt.le) ha'.2
        · have hgt : R₁ < y := by
            by_contra hle; push Not at hle; exact hy ⟨hge, hle⟩
          obtain ⟨a, ha⟩ := he_cov R₁ ⟨by linarith, le_rfl⟩
          have ha' : R₁ ∈ (P.closedRange (e a)).toSet := (hen0 (e a)) ▸ ha
          have hhi_top : (P.closedRange (e a)).hi = ⊤ := by
            have hle_hi : ((R₁ : ℝ) : EReal) ≤ (P.closedRange (e a)).hi := ha'.2
            have hk_lt := (e a).2
            unfold OddPosLeadPoly.closedRange at hle_hi ⊢
            split_ifs at hle_hi ⊢ with h0 h1 hlast
            · exfalso
              dsimp only at hle_hi
              have hcrit := hR₁_gt_crit ⟨0, h1⟩
              have hle : R₁ ≤ P.p.eval (P.extrPt ⟨0, h1⟩) := by exact_mod_cast hle_hi
              linarith [(abs_lt.mp hcrit).2]
            · rfl
            · exfalso
              dsimp only at hle_hi
              rcases le_max_iff.mp hle_hi with hL | hR
              · have hcrit := hR₁_gt_crit ⟨(e a).1 - 1, by omega⟩
                have hle : R₁ ≤ P.p.eval (P.extrPt ⟨(e a).1 - 1, by omega⟩) := by exact_mod_cast hL
                linarith [(abs_lt.mp hcrit).2]
              · have hcrit := hR₁_gt_crit ⟨(e a).1, hlast⟩
                have hle : R₁ ≤ P.p.eval (P.extrPt ⟨(e a).1, hlast⟩) := by exact_mod_cast hR
                linarith [(abs_lt.mp hcrit).2]
            · rfl
          refine ⟨a, ?_, ?_⟩
          · exact le_trans ha'.1 (by exact_mod_cast hgt.le)
          · rw [hhi_top]; exact le_top
    let φ : MonoWord n (tauBall P R₁ 0 le_rfl) →
        ConnectedComponents (robustLocus (matPoly (𝕜 := 𝕜) (n := n) P)) :=
      fun m => ((componentWord_bijective (𝕜 := 𝕜) (n := n) P).2 ⟨fun i => e (m.1 i), hfeas m⟩).choose
    have hφ_spec : ∀ m, componentWord P (φ m) = fun i => e (m.1 i) := fun m =>
      congrArg Subtype.val ((componentWord_bijective (𝕜 := 𝕜) (n := n) P).2 ⟨fun i => e (m.1 i), hfeas m⟩).choose_spec
    have hφ_inj : Function.Injective φ := by
      intro m1 m2 h
      have h1 := hφ_spec m1
      have h2 := hφ_spec m2
      rw [h] at h1
      apply Subtype.ext; funext i
      exact e.injective (congrFun (h1.symm.trans h2) i)
    let T := Finset.univ.image φ
    refine ⟨T, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, ← Nat.card_eq_fintype_card, card_monoWord n (tauBall P R₁ 0 le_rfl) (tauBall_pos P hR₁_pos le_rfl), hR₁_tau]
    · intro Y _
      choose v hv using fun i : Fin n => he_cov_univ (HermitianMat.sortedEig Y i)
      obtain ⟨m, hm_mem⟩ := mem_sorted_word_of_monotone_intervals
        (fun a => P.closedRange (e a)) hlo.monotone hhi.monotone
        (HermitianMat.sortedEig_monotone Y) hv
      refine Set.mem_iUnion₂.mpr ⟨φ m, Finset.mem_image_of_mem _ (Finset.mem_univ m), ?_⟩
      change Y ∈ closure (matPoly P '' componentSet (matPoly P) (φ m))
      rw [closedOutput_component_eq P (φ m)]
      intro i
      rw [hφ_spec m]
      exact hm_mem i
  · -- Lower bound: any cover of Set.univ covers Metric.closedBall 0 R₀
    intro T hcov
    have hR₀_tau : tauBall P R₀ 0 le_rfl = P.tau := htau_eq R₀ le_rfl
    have hTne : T.Nonempty := by
      obtain ⟨c, hcT, _⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ (0 : HermitianMat 𝕜 n)))
      exact ⟨c, hcT⟩
    have hW0 : W (compOutputs (𝕜 := 𝕜) (n := n) P) (Metric.closedBall 0 R₀) T.card ≤ 0 := by
      rw [W_le_iff_closed_nbhd_cover (compOutputs P) (isCompact_closedBall 0 R₀)
        ⟨0, Metric.mem_closedBall_self hR₀_pos.le⟩ hTne.card_pos 0]
      refine ⟨T, hTne, le_rfl, fun Y _ => ?_⟩
      obtain ⟨c, hcT, hYc⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ Y))
      refine Set.mem_iUnion₂.mpr ⟨c, hcT, ?_⟩
      show strategyErr (compOutputs P) c Y ≤ 0
      unfold strategyErr closedAttainable
      exact (Metric.infDist_zero_of_mem hYc).le
    have hle := (W_le_iff_ball (𝕜 := 𝕜) (n := n) P hR₀_pos le_rfl hTne.card_pos).mp hW0
    rwa [hR₀_tau] at hle

end ThresholdAndGlobalCount

section FlagshipMainTheorem

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- **Flagship Main Theorem (Operator Norm, §2 Eq. (1))**:
For any odd-degree real polynomial `P` with positive leading coefficient, any `n : ℕ`,
and any radius `R > 0` with `tauBall P R 0 le_rfl = P.tau` (e.g. any `R ≥ R₀` from
`exists_threshold_radius P`):
- `W_∞ = 0`,
- `W_j > 0` for every `1 ≤ j < Nat.choose (n + P.tau - 1) n`,
- `W_j = 0` for every `j ≥ Nat.choose (n + P.tau - 1) n`. -/
theorem flagship_main_theorem (P : OddPosLeadPoly)
    {R : ℝ} (hR : 0 < R) (htau : tauBall P R 0 le_rfl = P.tau) :
    let K : Set (HermitianMat 𝕜 n) := Metric.closedBall 0 R
    W_inf (compOutputs (𝕜 := 𝕜) (n := n) P) K = 0 ∧
    (∀ j : ℕ, 1 ≤ j → j < Nat.choose (n + P.tau - 1) n →
      0 < W (compOutputs (𝕜 := 𝕜) (n := n) P) K j) ∧
    (∀ j : ℕ, Nat.choose (n + P.tau - 1) n ≤ j →
      W (compOutputs (𝕜 := 𝕜) (n := n) P) K j = 0) := by
  have : Nonempty (ConnectedComponents (robustLocus (matPoly (𝕜 := 𝕜) (n := n) P))) :=
    nonempty_connectedComponents_matPoly P
  have : Finite (ConnectedComponents (robustLocus (matPoly (𝕜 := 𝕜) (n := n) P))) :=
    finite_connectedComponents_matPoly P
  set K : Set (HermitianMat 𝕜 n) := Metric.closedBall 0 R
  have hK : IsCompact K := isCompact_closedBall 0 R
  have hKne : K.Nonempty := ⟨0, Metric.mem_closedBall_self hR.le⟩
  have hK_pos : 1 ≤ Nat.choose (n + P.tau - 1) n :=
    Nat.choose_pos (by have := P.tau_pos; omega)
  have hW_ge : ∀ j : ℕ, Nat.choose (n + P.tau - 1) n ≤ j → W (compOutputs P) K j = 0 := by
    intro j hj
    have hj1 : 1 ≤ j := le_trans hK_pos hj
    have hle0 : W (compOutputs P) K j ≤ 0 := by
      rw [W_le_iff_ball P hR le_rfl hj1, htau]
      exact hj
    exact le_antisymm hle0 (W_nonneg_aux (compOutputs P) hK hKne hj1)
  have hW_lt : ∀ j : ℕ, 1 ≤ j → j < Nat.choose (n + P.tau - 1) n → 0 < W (compOutputs P) K j := by
    intro j hj1 hjlt
    have hnonneg : 0 ≤ W (compOutputs P) K j := W_nonneg_aux (compOutputs P) hK hKne hj1
    rcases lt_or_eq_of_le hnonneg with hpos | hzero
    · exact hpos
    · exfalso
      have hle : Nat.choose (n + P.tau - 1) n ≤ j := by
        rw [← htau]
        exact (W_le_iff_ball P hR le_rfl hj1).mp hzero.symm.le
      omega
  have hWinf : W_inf (compOutputs P) K = 0 := by
    have hle : W_inf (compOutputs P) K ≤ W (compOutputs P) K (Nat.choose (n + P.tau - 1) n) :=
      W_inf_le_W (compOutputs P) hK hKne (fun c => (componentSet_nonempty (matPoly P) c).image _) hK_pos
    have hnonneg : 0 ≤ W_inf (compOutputs P) K := by
      obtain ⟨y, hy⟩ := hKne
      have hbdd : BddAbove ((fun x => Metric.infDist x (globalClosure (compOutputs P))) '' K) :=
        (hK.image (Metric.lipschitz_infDist_pt (globalClosure (compOutputs P))).continuous).bddAbove
      exact le_trans Metric.infDist_nonneg (le_csSup hbdd ⟨y, hy, rfl⟩)
    rw [hW_ge _ le_rfl] at hle
    exact le_antisymm hle hnonneg
  exact ⟨hWinf, hW_lt, hW_ge⟩

/-- **Flagship Main Theorem (Any Norm on `hermitianSubmodule 𝕜 n`, §2 Eq. (1))**:
For EVERY real norm `N : RealNorm (hermitianSubmodule 𝕜 n)`, every `n : ℕ`, and every
`R > 0` with `tauBall P R 0 le_rfl = P.tau`, measuring errors in `N` on the compact set
`K_N = withHermitianNorm N '' Metric.closedBall 0 R` gives the EXACT same phase transition:
- `W_∞ = 0`,
- `W_j > 0` for `1 ≤ j < Nat.choose (n + P.tau - 1) n`,
- `W_j = 0` for `j ≥ Nat.choose (n + P.tau - 1) n`. -/
theorem flagship_main_theorem_any_norm (P : OddPosLeadPoly)
    (N : RealNorm (hermitianSubmodule 𝕜 n))
    {R : ℝ} (hR : 0 < R) (htau : tauBall P R 0 le_rfl = P.tau) :
    let SN := fun c => withHermitianNorm N '' compOutputs (𝕜 := 𝕜) (n := n) P c
    let KN := withHermitianNorm N '' Metric.closedBall (0 : HermitianMat 𝕜 n) R
    W_inf SN KN = 0 ∧
    (∀ j : ℕ, 1 ≤ j → j < Nat.choose (n + P.tau - 1) n → 0 < W SN KN j) ∧
    (∀ j : ℕ, Nat.choose (n + P.tau - 1) n ≤ j → W SN KN j = 0) := by
  have : Nonempty (ConnectedComponents (robustLocus (matPoly (𝕜 := 𝕜) (n := n) P))) :=
    nonempty_connectedComponents_matPoly P
  obtain ⟨c, C, hc, hC, hcomp⟩ := RealNorm.equiv_ambient (X := hermitianSubmodule 𝕜 n) N
  let e := toHermitianSubmodule (𝕜 := 𝕜) (n := n)
  let S_sub := fun comp => e '' compOutputs (𝕜 := 𝕜) (n := n) P comp
  let K_sub : Set (hermitianSubmodule 𝕜 n) := e '' Metric.closedBall (0 : HermitianMat 𝕜 n) R
  have hK : IsCompact (Metric.closedBall (0 : HermitianMat 𝕜 n) R) := isCompact_closedBall 0 R
  have hKne : (Metric.closedBall (0 : HermitianMat 𝕜 n) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR.le⟩
  have hK_sub : IsCompact K_sub := hK.image e.continuous
  have hK_sub_ne : K_sub.Nonempty := hKne.image _
  have hS_sub_ne : ∀ comp, (S_sub comp).Nonempty :=
    fun comp => ((componentSet_nonempty (matPoly P) comp).image _).image _
  -- Since e is an isometry, strategyErr, menuPointErr, menuErr, W, W_inf are preserved by e!
  have hinf_img : ∀ (Y : HermitianMat 𝕜 n) (T : Set (HermitianMat 𝕜 n)),
      Metric.infDist (e Y) (e '' T) = Metric.infDist Y T := by
    intro Y T
    by_cases hT : T.Nonempty
    · apply le_antisymm
      · rw [Metric.le_infDist hT]
        intro Z hZ
        have h := Metric.infDist_le_dist_of_mem (x := e Y) (Set.mem_image_of_mem e hZ)
        rwa [e.dist_eq Y Z] at h
      · rw [Metric.le_infDist (hT.image e)]
        rintro _ ⟨Z, hZ, rfl⟩
        have h := Metric.infDist_le_dist_of_mem (x := Y) hZ
        rwa [← e.dist_eq Y Z] at h
    · rw [Set.not_nonempty_iff_eq_empty.mp hT, Set.image_empty, Metric.infDist_empty, Metric.infDist_empty]
  have hstrat_eq : ∀ comp Y, strategyErr S_sub comp (e Y) = strategyErr (compOutputs P) comp Y := by
    intro comp Y
    rw [strategyErr_eq_infDist_S, strategyErr_eq_infDist_S]
    exact hinf_img Y (compOutputs P comp)
  have hW_eq : ∀ j, W S_sub K_sub j = W (compOutputs (𝕜 := 𝕜) (n := n) P) (Metric.closedBall 0 R) j := by
    intro j
    have hmenu_eq : ∀ (T : Finset (ConnectedComponents (robustLocus (matPoly (𝕜 := 𝕜) (n := n) P)))) (hT : T.Nonempty),
        menuErr S_sub K_sub T hT = menuErr (compOutputs (𝕜 := 𝕜) (n := n) P) (Metric.closedBall 0 R) T hT := by
      intro T hT
      unfold menuErr
      congr 1; ext r
      simp only [Set.mem_image, K_sub]
      constructor
      · rintro ⟨_, ⟨Y, hY, rfl⟩, rfl⟩
        refine ⟨Y, hY, ?_⟩
        unfold menuPointErr
        exact (Finset.inf'_congr hT rfl fun comp _ => hstrat_eq comp Y).symm
      · rintro ⟨Y, hY, rfl⟩
        refine ⟨e Y, ⟨Y, hY, rfl⟩, ?_⟩
        unfold menuPointErr
        exact Finset.inf'_congr hT rfl fun comp _ => hstrat_eq comp Y
    unfold W
    congr 1; ext r
    simp only [Set.mem_ofPred_eq]
    constructor <;> (rintro ⟨T, hT, hcard, hr⟩; exact ⟨T, hT, hcard, by rw [hr, hmenu_eq T hT]⟩)
  have hWinf_eq : W_inf S_sub K_sub = W_inf (compOutputs (𝕜 := 𝕜) (n := n) P) (Metric.closedBall 0 R) := by
    have hglob : e '' (⋃ comp, compOutputs P comp) = ⋃ comp, S_sub comp :=
      Set.image_iUnion
    have hinf_eq : ∀ Y, Metric.infDist (e Y) (globalClosure S_sub) =
        Metric.infDist Y (globalClosure (compOutputs P)) := by
      intro Y
      unfold globalClosure
      rw [Metric.infDist_closure, Metric.infDist_closure, ← hglob]
      exact hinf_img Y (⋃ comp, compOutputs P comp)
    unfold W_inf
    congr 1; ext r
    simp only [Set.mem_image, K_sub]
    constructor
    · rintro ⟨_, ⟨Y, hY, rfl⟩, rfl⟩; exact ⟨Y, hY, (hinf_eq Y).symm⟩
    · rintro ⟨Y, hY, rfl⟩; exact ⟨e Y, ⟨Y, hY, rfl⟩, hinf_eq Y⟩
  -- Rewrite SN and KN via WithNorm.ofX N '' S_sub and WithNorm.ofX N '' K_sub
  have hSN_eq : (fun comp => withHermitianNorm N '' compOutputs (𝕜 := 𝕜) (n := n) P comp) =
      (fun comp => WithNorm.ofX N '' S_sub comp) :=
    funext fun comp => Set.image_comp (WithNorm.ofX N) e (compOutputs P comp)
  have hKN_eq : withHermitianNorm N '' Metric.closedBall (0 : HermitianMat 𝕜 n) R =
      WithNorm.ofX N '' K_sub :=
    Set.image_comp (WithNorm.ofX N) e (Metric.closedBall 0 R)
  obtain ⟨hWinf0, hW_lt, hW_ge⟩ := flagship_main_theorem (𝕜 := 𝕜) (n := n) P hR htau
  rw [← hWinf_eq] at hWinf0
  refine ⟨?_, ?_, ?_⟩
  · rw [hSN_eq, hKN_eq]
    exact W_inf_withNorm_eq_zero_of_eq_zero N hC (fun x => (hcomp x).2) S_sub hS_sub_ne hK_sub hK_sub_ne hWinf0
  · intro j hj1 hjlt
    rw [hSN_eq, hKN_eq]
    have hpos : 0 < W S_sub K_sub j := by rw [hW_eq]; exact hW_lt j hj1 hjlt
    have hlb := (W_withNorm_bounds N hc hC hcomp S_sub hS_sub_ne hK_sub hK_sub_ne hj1).1
    exact lt_of_lt_of_le (mul_pos hc hpos) hlb
  · intro j hj
    rw [hSN_eq, hKN_eq]
    have hK_pos : 1 ≤ Nat.choose (n + P.tau - 1) n :=
      Nat.choose_pos (by have := P.tau_pos; omega)
    have hj1 : 1 ≤ j := le_trans hK_pos hj
    have h0 : W S_sub K_sub j = 0 := by rw [hW_eq]; exact hW_ge j hj
    have hub := (W_withNorm_bounds N hc hC hcomp S_sub hS_sub_ne hK_sub hK_sub_ne hj1).2
    have hlb := (W_withNorm_bounds N hc hC hcomp S_sub hS_sub_ne hK_sub hK_sub_ne hj1).1
    rw [h0, mul_zero] at hub hlb
    exact le_antisymm hub hlb

/-- The Glaeser stable core of `matPoly P` coincides with its robust locus (and open locus),
since `robustLocus (matPoly P) = openLocus (matPoly P)` by Lemma 1. -/
theorem stableCore_matPoly_eq_robustLocus (P : OddPosLeadPoly) :
    stableCore (matPoly (𝕜 := 𝕜) (n := n) P) = robustLocus (matPoly (𝕜 := 𝕜) (n := n) P) :=
  Set.Subset.antisymm
    ((stableCore_subset_openLocus (matPoly P)).trans (robustLocus_eq_openLocus_matPoly P).symm.subset)
    (robustLocus_subset_stableCore (matPoly P))

/-- **Unconditional Presentation Minimality (§2)**: For EVERY continuous surjection
`q : Q → HermitianMat 𝕜 n` (with NO `IsOpenMap` assumption), the lifted map
`f' = matPoly P ∘ q` satisfies:
- `W_inf_target f' K = 0`,
- `W_R (matPoly P) K j ≤ W_R f' K j` (and `0 < W_R f' K j` for `1 ≤ j < Nat.choose (n + P.tau - 1) n`),
- `W_R (matPoly P) K j ≤ W_M f' K j` (and `0 < W_M f' K j` for `1 ≤ j < Nat.choose (n + P.tau - 1) n`). -/
theorem flagship_presentation_minimality (P : OddPosLeadPoly)
    {Q : Type*} [TopologicalSpace Q] {q : Q → HermitianMat 𝕜 n}
    (hq_cont : Continuous q) (hq_surj : Function.Surjective q)
    {R : ℝ} (hR : 0 < R) (htau : tauBall P R 0 le_rfl = P.tau) :
    let K : Set (HermitianMat 𝕜 n) := Metric.closedBall 0 R
    let f : HermitianMat 𝕜 n → HermitianMat 𝕜 n := matPoly (𝕜 := 𝕜) (n := n) P
    let f' : Q → HermitianMat 𝕜 n := f ∘ q
    W_inf_target f' K = 0 ∧
    (∀ [Nonempty (ConnectedComponents (robustLocus f'))] (j : ℕ), 1 ≤ j →
      W_R f K j ≤ W_R f' K j ∧
      (j < Nat.choose (n + P.tau - 1) n → 0 < W_R f' K j)) ∧
    (∀ [Nonempty (ConnectedComponents (stableCore f'))] (j : ℕ), 1 ≤ j →
      W_R f K j ≤ W_M f' K j ∧
      (j < Nat.choose (n + P.tau - 1) n → 0 < W_M f' K j)) := by
  let f : HermitianMat 𝕜 n → HermitianMat 𝕜 n := matPoly (𝕜 := 𝕜) (n := n) P
  let K : Set (HermitianMat 𝕜 n) := Metric.closedBall 0 R
  have : Nonempty (ConnectedComponents (robustLocus f)) :=
    nonempty_connectedComponents_matPoly P
  have heq : stableCore f = robustLocus f := stableCore_matPoly_eq_robustLocus P
  have : Nonempty (ConnectedComponents (stableCore f)) := by
    obtain ⟨c0⟩ := nonempty_connectedComponents_matPoly (𝕜 := 𝕜) (n := n) P
    obtain ⟨A, hA⟩ := componentSet_nonempty f c0
    exact ⟨ConnectedComponents.mk ⟨A, heq ▸ componentSet_subset_robustLocus f c0 hA⟩⟩
  have hK : IsCompact K := isCompact_closedBall 0 R
  have hKne : K.Nonempty := ⟨0, Metric.mem_closedBall_self hR.le⟩
  obtain ⟨_, hW_lt, _⟩ := flagship_main_theorem (𝕜 := 𝕜) (n := n) P hR htau
  refine ⟨?_, ?_, ?_⟩
  · -- W_inf_target (f ∘ q) K = 0 because f ∘ q is surjective onto HermitianMat 𝕜 n
    rw [W_inf_target_comp f hq_surj K]
    unfold W_inf_target
    have hrange : closure (Set.range f) = Set.univ := by
      rw [(surjective_matPoly (𝕜 := 𝕜) (n := n) P).range_eq, closure_univ]
    rw [hrange]
    have hconst : (fun x : HermitianMat 𝕜 n => Metric.infDist x Set.univ) '' K = {0} := by
      ext r
      simp only [Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, _, rfl⟩
        exact Metric.infDist_zero_of_mem (Set.mem_univ x)
      · rintro rfl
        obtain ⟨x, hx⟩ := hKne
        exact ⟨x, hx, Metric.infDist_zero_of_mem (Set.mem_univ x)⟩
    rw [hconst, csSup_singleton]
  · intro _ j hj1
    have hEq := W_M_eq_W_R_of_stableCore_eq_robustLocus f heq hK hKne hj1
    have hle : W_R f K j ≤ W_R (f ∘ q) K j := by
      rw [hEq]
      exact W_M_le_W_R_comp f hq_cont hq_surj hK hKne hj1
    exact ⟨hle, fun hjlt => lt_of_lt_of_le (hW_lt j hj1 hjlt) hle⟩
  · intro _ j hj1
    have hEq := W_M_eq_W_R_of_stableCore_eq_robustLocus f heq hK hKne hj1
    have hle : W_R f K j ≤ W_M (f ∘ q) K j := by
      rw [hEq]
      exact W_M_le_W_M_comp f hq_cont hq_surj hK hKne hj1
    exact ⟨hle, fun hjlt => lt_of_lt_of_le (hW_lt j hj1 hjlt) hle⟩

/-- **Sharp Odd-Degree Upper Bound (§2)**:
For every odd-degree real polynomial `P` with positive leading coefficient and every `n`,
`K(n, τ) ≤ Nat.choose (n + (deg P - 1) / 2) n`,
and for every odd degree `D = 2 * r - 1` (`r ≥ 1`), this bound is attained. -/
theorem flagship_degree_bound (P : OddPosLeadPoly) (n : ℕ) :
    Nat.choose (n + P.tau - 1) n ≤ Nat.choose (n + (P.p.natDegree - 1) / 2) n :=
  P.strategyCount_le_degree_bound n

theorem flagship_sharp_degree_bound (n r : ℕ) (hr : 1 ≤ r) :
    ∃ P : OddPosLeadPoly,
      P.p.natDegree = 2 * r - 1 ∧
      Nat.choose (n + P.tau - 1) n = Nat.choose (n + (P.p.natDegree - 1) / 2) n :=
  sharp_strategyCount_degree_bound n r hr

end FlagshipMainTheorem

end StructureCompetition.MatrixPolynomial
