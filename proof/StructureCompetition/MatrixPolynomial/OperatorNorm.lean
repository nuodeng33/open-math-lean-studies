module

public import StructureCompetition.MatrixPolynomial.MatrixComponents
public import StructureCompetition.FiniteCover

/-!
# Operator-Norm Error Curves, Cubic Schatten Targets, and Block Composition (§4–§5)

Formalizes §4 and §5 of MATRIX-POLYNOMIAL.md:
- Exact operator-norm distance characterization to closed component outputs B_w.
- Ordering of minimal closed-interval covers on [-R, R] and feasibility of monotone words.
- §5 Eq. (4): Operator-norm ball of radius R > 0:
  W (matPolyComp P) (closedBall 0 R) j ≤ δ ↔ Nat.choose (n + τ_δ(R) - 1) n ≤ j.
- §5 Eq. (5): Operator-norm sphere of radius R > 0:
  For τ = τ_δ(R) ≥ 2:
    W (matPolyComp P) (sphere 0 R) j ≤ δ ↔
      Nat.choose (n + τ - 1) n - Nat.choose (n + τ - 3) n ≤ j.
  For τ = 1: W (matPolyComp P) (sphere 0 R) j ≤ δ for all j ≥ 1.
- §4 Cubic model (p(u) = u^3 - 3a^2 u, b = 2a^3 > 0):
  When 0 < b < n^(-1/t), all n + 1 closed outputs have private unit Schatten t-norm targets.
- §5 Block composition on operator-norm balls (combining MultisetCounting.card_block_monoWords).
-/

@[expose] public section

namespace StructureCompetition.MatrixPolynomial

open Matrix Polynomial Set Filter Topology Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

instance : Zero (HermitianMat 𝕜 n) := ⟨⟨0, Matrix.isHermitian_zero⟩⟩

lemma isClosed_isHermitian : IsClosed { A : Matrix (Fin n) (Fin n) 𝕜 | A.IsHermitian } := by
  rw [← isSeqClosed_iff_isClosed]
  intro u A hu hlim
  change Aᴴ = A
  ext i j
  have hentry : ∀ (a b : Fin n), Tendsto (fun m => u m a b) atTop (𝓝 (A a b)) := by
    intro a b
    rw [Metric.tendsto_atTop] at hlim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hlim ε hε
    refine ⟨N, fun m hm => ?_⟩
    have hnorm : ‖u m - A‖ < ε := by simpa [dist_eq_norm] using hN m hm
    have hle : ‖(u m - A) a b‖ ≤ ‖u m - A‖ := by
      let e := EuclideanSpace.basisFun (Fin n) 𝕜
      have hentry_eq : (u m - A) a b = ⟪e a, (u m - A).toEuclideanLin (e b)⟫_𝕜 := by
        simp [e, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_eq_star_dotProduct,
          Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Pi.single_apply, Finset.sum_ite_eq']
      rw [hentry_eq]
      have h1 : ‖⟪e a, (u m - A).toEuclideanLin (e b)⟫_𝕜‖ ≤ ‖e a‖ * ‖(u m - A).toEuclideanLin (e b)‖ :=
        norm_inner_le_norm _ _
      have h2 : ‖(u m - A).toEuclideanLin (e b)‖ ≤ ‖u m - A‖ * ‖e b‖ :=
        Matrix.l2_opNorm_mulVec (u m - A) (e b)
      have hea : ‖e a‖ = 1 := e.orthonormal.1 a
      have heb : ‖e b‖ = 1 := e.orthonormal.1 b
      rw [hea, one_mul] at h1
      rw [heb, mul_one] at h2
      exact h1.trans h2
    rw [dist_eq_norm]
    exact lt_of_le_of_lt hle hnorm
  have h1 : Tendsto (fun m => star (u m j i)) atTop (𝓝 (star (A j i))) :=
    (continuous_star.tendsto _).comp (hentry j i)
  have h2 : Tendsto (fun m => u m i j) atTop (𝓝 (A i j)) := hentry i j
  have heq : (fun m => star (u m j i)) = fun m => u m i j := by
    funext m; exact congrFun (congrFun (hu m).eq i) j
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

instance : ProperSpace (HermitianMat 𝕜 n) := by
  have : ProperSpace (Matrix (Fin n) (Fin n) 𝕜) := FiniteDimensional.proper 𝕜 _
  refine ⟨fun x r => ?_⟩
  have hcomp : IsCompact (Metric.closedBall x.1 r ∩ { A : Matrix (Fin n) (Fin n) 𝕜 | A.IsHermitian }) :=
    (isCompact_closedBall x.1 r).inter_right isClosed_isHermitian
  have hpre : (Subtype.val ⁻¹' (Metric.closedBall x.1 r ∩ { A : Matrix (Fin n) (Fin n) 𝕜 | A.IsHermitian }) :
      Set (HermitianMat 𝕜 n)) = Metric.closedBall x r := by
    ext y; simp [Metric.mem_closedBall, Subtype.dist_eq, y.2]
  rw [← hpre]
  exact Topology.IsClosedEmbedding.isCompact_preimage
    ⟨⟨Topology.IsInducing.subtypeVal, Subtype.val_injective⟩, by simpa using isClosed_isHermitian⟩ hcomp

/-! ### Component Output Family and Operator-Norm Distance -/

/-- The family of open component outputs S_c = matPoly P '' componentSet (matPoly P) c. -/
noncomputable def compOutputs (P : OddPosLeadPoly) :
    ConnectedComponents (robustLocus (matPoly (𝕜 := 𝕜) (n := n) P)) → Set (HermitianMat 𝕜 n) :=
  fun c => matPoly P '' componentSet (matPoly P) c

/-- The robust locus of matPoly P is always nonempty (e.g. a diagonal matrix with distinct
large eigenvalues avoiding all extrema and collisions). -/
instance nonempty_connectedComponents_matPoly (P : OddPosLeadPoly) :
    Nonempty (ConnectedComponents (robustLocus (matPoly (𝕜 := 𝕜) (n := n) P))) := by
  -- Use the rightmost increasing branch k = P.numExtr, whose openRange is unbounded above!
  let k : Fin (P.numExtr + 1) := ⟨P.numExtr, Nat.lt_succ_self _⟩
  have hopen_unb : ∀ M : ℝ, ∃ y ∈ openRange P k, M < y := by
    intro M
    have htop := P.tendsto_atTop
    obtain ⟨X0, hX0⟩ := (Filter.tendsto_atTop.mp htop (M + 1)).exists_forall_of_atTop
    let x := max X0 (if h : 0 < P.numExtr then P.extrPt ⟨P.numExtr - 1, by omega⟩ + 1 else 0)
    have hx_in : x ∈ P.openInterval k := by
      unfold OddPosLeadPoly.openInterval; dsimp only [k]
      rw [dite_eq_right (lt_irrefl P.numExtr)]
      by_cases h0 : 0 < P.numExtr
      · rw [dite_eq_left h0]
        refine ⟨EReal.coe_lt_coe_iff.mpr ?_, EReal.coe_lt_top x⟩
        have hle : P.extrPt ⟨P.numExtr - 1, by omega⟩ + 1 ≤ x := by
          dsimp [x]; rw [dite_eq_left h0]; exact le_max_right _ _
        linarith
      · rw [dite_eq_right h0]
        exact ⟨EReal.bot_lt_coe x, EReal.coe_lt_top x⟩
    exact ⟨P.p.eval x, ⟨x, hx_in, rfl⟩, by linarith [hX0 x (le_max_left _ _)]⟩
  have hex_seq : ∃ y : Fin n → ℝ, StrictMono y ∧ ∀ i, y i ∈ openRange P k := by
    have hrec : ∀ m : ℕ, ∃ f : Fin m → ℝ, StrictMono f ∧ ∀ i, f i ∈ openRange P k := by
      intro m
      induction m with
      | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
      | succ m ih =>
        obtain ⟨f, hf_mono, hf_mem⟩ := ih
        let M : ℝ := if hm : 0 < m then f ⟨m - 1, by omega⟩ else 0
        obtain ⟨y_new, hy_mem, hy_gt⟩ := hopen_unb M
        refine ⟨Fin.snoc f y_new, ?_, ?_⟩
        · intro i j hij
          by_cases hj : j.1 < m
          · have hij' : i.1 < j.1 := hij
            have hi : i.1 < m := lt_trans hij' hj
            rw [show i = Fin.castSucc ⟨i.1, hi⟩ from Fin.ext rfl,
              show j = Fin.castSucc ⟨j.1, hj⟩ from Fin.ext rfl,
              Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hf_mono (Fin.mk_lt_mk.mpr hij')
          · have hij' : i.1 < j.1 := hij
            have hjeq : j = Fin.last m := Fin.ext (by have := j.2; dsimp [Fin.last]; omega)
            have hi : i.1 < m := by have := j.2; omega
            rw [hjeq, Fin.snoc_last, show i = Fin.castSucc ⟨i.1, hi⟩ from Fin.ext rfl, Fin.snoc_castSucc]
            have hle : f ⟨i.1, hi⟩ ≤ M := by
              dsimp [M]; rw [dite_eq_left (by omega : 0 < m)]
              exact hf_mono.monotone (show (⟨i.1, hi⟩ : Fin m) ≤ ⟨m - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
            linarith
        · intro i
          by_cases hi : i.1 < m
          · rw [show i = Fin.castSucc ⟨i.1, hi⟩ from Fin.ext rfl, Fin.snoc_castSucc]
            exact hf_mem ⟨i.1, hi⟩
          · rw [show i = Fin.last m from Fin.ext (by have := i.2; dsimp [Fin.last]; omega), Fin.snoc_last]
            exact hy_mem
    exact hrec n
  obtain ⟨y, hy_strict, hy_mem⟩ := hex_seq
  have hfeas : IsFeasibleWord P (fun _ : Fin n => k) :=
    ⟨y, hy_strict.monotone, hy_mem, fun _ _ _ => rfl⟩
  obtain ⟨c, _⟩ := (componentWord_bijective (𝕜 := 𝕜) (n := n) P).2 ⟨fun _ => k, hfeas⟩
  exact ⟨c⟩

/-- Necessity for operator-norm strategyErr: if strategyErr (compOutputs P) c Y ≤ δ,
then every sorted eigenvalue of Y lies in ((P.closedRange (componentWord P c i)).enlarge δ).toSet. -/
lemma sortedEig_mem_enlarge_of_strategyErr_le (P : OddPosLeadPoly)
    (c : ConnectedComponents (robustLocus (matPoly (𝕜 := 𝕜) (n := n) P)))
    {Y : HermitianMat 𝕜 n} {δ : ℝ} (hδ : 0 ≤ δ)
    (herr : strategyErr (compOutputs P) c Y ≤ δ) (i : Fin n) :
    HermitianMat.sortedEig Y i ∈ ((P.closedRange (componentWord P c i)).enlarge δ hδ).toSet := by
  have hcl_ne : (closedAttainable (compOutputs P) c).Nonempty :=
    ((componentSet_nonempty (matPoly P) c).image _).closure
  -- For every ε > 0, there is Z ∈ closedAttainable (compOutputs P) c with dist Y Z < δ + ε.
  have happrox : ∀ ε > 0, ∃ z ∈ (P.closedRange (componentWord P c i)).toSet,
      |HermitianMat.sortedEig Y i - z| < δ + ε := by
    intro ε hε
    have hlt : Metric.infDist Y (closedAttainable (compOutputs P) c) < δ + ε := by
      change strategyErr (compOutputs P) c Y < δ + ε
      linarith
    obtain ⟨Z, hZ, hdist⟩ := (Metric.infDist_lt_iff hcl_ne).mp hlt
    have hZ_eig : HermitianMat.sortedEig Z i ∈ (P.closedRange (componentWord P c i)).toSet := by
      change Z ∈ closure (matPoly P '' componentSet (matPoly P) c) at hZ
      rw [closedOutput_component_eq P c] at hZ
      exact hZ i
    rw [Subtype.dist_eq, dist_eq_norm] at hdist
    exact ⟨HermitianMat.sortedEig Z i, hZ_eig, lt_of_le_of_lt (HermitianMat.weyl_ineq Y Z i) hdist⟩
  -- Deduce membership in enlarge δ from membership in enlarge (δ + ε) for all ε > 0.
  unfold ClosedInterval.enlarge ClosedInterval.toSet
  simp only [Set.mem_ofPred_eq]
  constructor
  · cases hlo : (P.closedRange (componentWord P c i)).lo using EReal.rec with
    | bot => exact bot_le
    | top =>
      obtain ⟨z, hz, _⟩ := happrox 1 zero_lt_one
      have hz1 : (P.closedRange (componentWord P c i)).lo ≤ (z : EReal) := hz.1
      rw [hlo] at hz1
      exact absurd hz1 (not_le_of_gt (EReal.coe_lt_top z))
    | coe a =>
      have hreal : a - δ ≤ HermitianMat.sortedEig Y i := by
        by_contra hlt; push Not at hlt
        let ε := (a - δ - HermitianMat.sortedEig Y i) / 2
        obtain ⟨z, hz, hdist⟩ := happrox ε (half_pos (by linarith))
        have hz1 : (P.closedRange (componentWord P c i)).lo ≤ (z : EReal) := hz.1
        rw [hlo, EReal.coe_le_coe_iff] at hz1
        have h1 := (abs_lt.mp hdist).1
        dsimp only [ε] at h1; linarith
      change ((a : EReal) - (δ : EReal)) ≤ (HermitianMat.sortedEig Y i : EReal)
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      exact hreal
  · cases hhi : (P.closedRange (componentWord P c i)).hi using EReal.rec with
    | top => exact le_top
    | bot =>
      obtain ⟨z, hz, _⟩ := happrox 1 zero_lt_one
      have hz2 : (z : EReal) ≤ (P.closedRange (componentWord P c i)).hi := hz.2
      rw [hhi] at hz2
      exact absurd hz2 (not_le_of_gt (EReal.bot_lt_coe z))
    | coe b =>
      have hreal : HermitianMat.sortedEig Y i ≤ b + δ := by
        by_contra hlt; push Not at hlt
        let ε := (HermitianMat.sortedEig Y i - (b + δ)) / 2
        obtain ⟨z, hz, hdist⟩ := happrox ε (half_pos (by linarith))
        have hz2 : (z : EReal) ≤ (P.closedRange (componentWord P c i)).hi := hz.2
        rw [hhi, EReal.coe_le_coe_iff] at hz2
        have h2 := (abs_lt.mp hdist).2
        dsimp only [ε] at h2; linarith
      change (HermitianMat.sortedEig Y i : EReal) ≤ ((b : EReal) + (δ : EReal))
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      exact hreal

/-- Sufficiency for operator-norm strategyErr when the component's closed intervals are
monotone in both lo and hi: if every sortedEig Y i lies in ((P.closedRange (w i)).enlarge δ).toSet,
then strategyErr (compOutputs P) c Y ≤ δ. -/
lemma strategyErr_le_of_monotone_enlarge (P : OddPosLeadPoly)
    (c : ConnectedComponents (robustLocus (matPoly (𝕜 := 𝕜) (n := n) P)))
    (hlo : Monotone (fun i => (P.closedRange (componentWord P c i)).lo))
    (hhi : Monotone (fun i => (P.closedRange (componentWord P c i)).hi))
    {Y : HermitianMat 𝕜 n} {δ : ℝ} (hδ : 0 ≤ δ)
    (hmem : ∀ i : Fin n, HermitianMat.sortedEig Y i ∈ ((P.closedRange (componentWord P c i)).enlarge δ hδ).toSet) :
    strategyErr (compOutputs P) c Y ≤ δ := by
  let w := componentWord P c
  have hne_I : ∀ i : Fin n, (P.closedRange (w i)).toSet.Nonempty := by
    intro i
    obtain ⟨y0, _, hy0_mem, _⟩ := isFeasibleWord_componentWord P c
    exact ⟨y0 i, openRange_subset_closedRange P (w i) (hy0_mem i)⟩
  let z : Fin n → ℝ := fun i => (P.closedRange (w i)).clip (HermitianMat.sortedEig Y i)
  have hz_mono : Monotone z := fun i j hij =>
    ClosedInterval.clip_mono (hlo hij) (hhi hij) (HermitianMat.sortedEig_monotone Y hij)
  have hz_mem : ∀ i : Fin n, z i ∈ (P.closedRange (w i)).toSet := fun i =>
    ClosedInterval.clip_mem (P.closedRange (w i)) (HermitianMat.sortedEig Y i)
  have hz_dist : ∀ i : Fin n, |z i - HermitianMat.sortedEig Y i| ≤ δ := fun i =>
    ClosedInterval.abs_clip_sub_le (P.closedRange (w i)) hδ (hmem i)
  let U := HermitianMat.sortedUnitary Y
  let Z : HermitianMat 𝕜 n := HermitianMat.conj U (HermitianMat.diag z)
  have hZ_in : Z ∈ closedAttainable (compOutputs P) c := by
    change Z ∈ closure (matPoly P '' componentSet (matPoly P) c)
    rw [closedOutput_component_eq P c]
    intro i
    rw [show HermitianMat.sortedEig Z = z by
      rw [sortedEig_conj, HermitianMat.sortedEig_diag hz_mono]]
    exact hz_mem i
  have hdist_le : dist Y Z ≤ δ := by
    rw [Subtype.dist_eq, dist_eq_norm]
    have hY_eq : Y = HermitianMat.conj U (HermitianMat.diag (HermitianMat.sortedEig Y)) :=
      HermitianMat.spectral_eq_conj_sortedDiag Y
    conv_lhs => rw [hY_eq]
    have hsub : (HermitianMat.conj U (HermitianMat.diag (HermitianMat.sortedEig Y))).1 -
        (HermitianMat.conj U (HermitianMat.diag z)).1 =
        (HermitianMat.conj U (HermitianMat.diag (fun i => HermitianMat.sortedEig Y i - z i))).1 := by
      simp only [HermitianMat.conj, HermitianMat.diag]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hsub, HermitianMat.opNorm_conj, HermitianMat.opNorm_le_iff _ hδ]
    intro k
    have heig_mem : ∃ i : Fin n,
        HermitianMat.sortedEig (HermitianMat.diag (𝕜 := 𝕜) (fun j => HermitianMat.sortedEig Y j - z j)) k =
          HermitianMat.sortedEig Y i - z i := by
      let D : HermitianMat 𝕜 n := HermitianMat.diag (fun j => HermitianMat.sortedEig Y j - z j)
      let v := HermitianMat.sortedBasis D k
      have hv_ne : v ≠ 0 := (HermitianMat.sortedBasis D).orthonormal.ne_zero k
      let e := EuclideanSpace.basisFun (Fin n) 𝕜
      have hex : ∃ i : Fin n, ⟪e i, v⟫_𝕜 ≠ 0 := by
        by_contra hall; push Not at hall
        exact hv_ne (by rw [← e.sum_repr' v]; simp [hall])
      obtain ⟨i, hi⟩ := hex
      refine ⟨i, ?_⟩
      have hDv := HermitianMat.toEuclideanLin_sortedBasis D k
      have hDei : D.1.toEuclideanLin (e i) = ((HermitianMat.sortedEig Y i - z i : ℝ) : 𝕜) • e i := by
        ext j
        simp only [D, HermitianMat.diag, e, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          PiLp.toLp_apply, Matrix.mulVec_diagonal, EuclideanSpace.basisFun_apply,
          PiLp.smul_apply, smul_eq_mul]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr D.2) (e i) v
      rw [hDei, hDv, inner_smul_left, inner_smul_right] at hsym
      simp only [RCLike.conj_ofReal] at hsym
      exact (RCLike.ofReal_injective (mul_right_cancel₀ hi hsym)).symm
    obtain ⟨i, hi⟩ := heig_mem
    rw [hi, abs_sub_comm]
    exact hz_dist i
  exact (Metric.infDist_le_dist_of_mem hZ_in).trans hdist_le

/-! ### Minimal Interval Cover Ordering and Feasibility of Monotone Words -/

/-- The enlarged branch range family I_k^δ = (P.closedRange k).enlarge δ. -/
noncomputable def enlargedRanges (P : OddPosLeadPoly) (δ : ℝ) (hδ : 0 ≤ δ) :
    Fin (P.numExtr + 1) → ClosedInterval :=
  fun k => (P.closedRange k).enlarge δ hδ

/-- Minimum number τ_δ(R) of δ-enlarged branch ranges needed to cover [-R, R]. -/
noncomputable abbrev tauBall (P : OddPosLeadPoly) (R δ : ℝ) (hδ : 0 ≤ δ) : ℕ :=
  minCoverCount (enlargedRanges P δ hδ) (Set.Icc (-R) R)

lemma enlargedRanges_cover_univ (P : OddPosLeadPoly) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsIntervalCover (enlargedRanges P δ hδ) Set.univ Finset.univ := by
  intro y _
  obtain ⟨k, _, hk⟩ := Set.mem_iUnion₂.mp (P.closedRange_covers_univ (Set.mem_univ y))
  exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_univ k, (P.closedRange k).subset_enlarge hδ hk⟩

lemma tauBall_pos (P : OddPosLeadPoly) {R δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ) :
    0 < tauBall P R δ hδ := by
  have hcov : IsIntervalCover (enlargedRanges P δ hδ) (Set.Icc (-R) R) Finset.univ :=
    (Set.subset_univ _).trans (enlargedRanges_cover_univ P hδ)
  exact minCoverCount_pos_of_nonempty (enlargedRanges P δ hδ) ⟨0, by linarith, by linarith⟩ hcov

/-- Helper: every openRange P k is nonempty and unboundedly dense in (P.closedRange k).toSet;
specifically its supremum equals (P.closedRange k).hi. -/
lemma exists_mem_openRange_gt (P : OddPosLeadPoly) (k : Fin (P.numExtr + 1)) {t : ℝ}
    (ht : (t : EReal) < (P.closedRange k).hi) :
    ∃ y ∈ openRange P k, t < y := by
  -- Pick any b ∈ openRange P k. If t < b we are done; else pick a ∈ (P.closedRange k).toSet with t < a and use mem_openRange_of_between_closedRange!
  have hne_open : (openRange P k).Nonempty := by
    -- Pick a point in P.openInterval k
    unfold openRange
    by_cases hk0 : k.1 = 0
    · by_cases h1 : 0 < P.numExtr
      · refine ⟨P.p.eval (P.extrPt ⟨0, h1⟩ - 1), P.extrPt ⟨0, h1⟩ - 1, ?_, rfl⟩
        unfold OddPosLeadPoly.openInterval; dsimp only
        rw [dite_eq_right (by omega : ¬ 0 < k.1), dite_eq_left (by omega : k.1 < P.numExtr)]
        have hidx : (⟨k.1, by omega⟩ : Fin P.numExtr) = ⟨0, h1⟩ := Fin.ext hk0
        rw [hidx]
        exact ⟨EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      · refine ⟨P.p.eval 0, 0, ?_, rfl⟩
        unfold OddPosLeadPoly.openInterval; dsimp only
        rw [dite_eq_right (by omega : ¬ 0 < k.1), dite_eq_right (by omega : ¬ k.1 < P.numExtr)]
        exact ⟨EReal.bot_lt_coe 0, EReal.coe_lt_top 0⟩
    · by_cases h1 : k.1 < P.numExtr
      · let xL := P.extrPt ⟨k.1 - 1, by have := k.2; omega⟩
        let xR := P.extrPt ⟨k.1, h1⟩
        have hlt : xL < xR := P.extrPt_strictMono (Fin.mk_lt_mk.mpr (by omega))
        refine ⟨P.p.eval ((xL + xR) / 2), (xL + xR) / 2, ?_, rfl⟩
        unfold OddPosLeadPoly.openInterval; dsimp only
        rw [dite_eq_left (by omega : 0 < k.1), dite_eq_left h1]
        exact ⟨EReal.coe_lt_coe_iff.mpr (by linarith), EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      · let xL := P.extrPt ⟨k.1 - 1, by have := k.2; omega⟩
        refine ⟨P.p.eval (xL + 1), xL + 1, ?_, rfl⟩
        unfold OddPosLeadPoly.openInterval; dsimp only
        rw [dite_eq_left (by omega : 0 < k.1), dite_eq_right h1]
        exact ⟨EReal.coe_lt_coe_iff.mpr (by linarith), EReal.coe_lt_top _⟩
  obtain ⟨b, hb⟩ := hne_open
  by_cases htb : t < b
  · exact ⟨b, hb, htb⟩
  · -- b ≤ t < hi; pick a ∈ (P.closedRange k).toSet with t < a, then midpoint (t + a) / 2 is in openRange!
    have hex_a : ∃ a ∈ (P.closedRange k).toSet, t < a := by
      cases hhi : (P.closedRange k).hi using EReal.rec with
      | bot =>
        rw [hhi] at ht; exact absurd ht (not_lt_of_ge bot_le)
      | top =>
        refine ⟨max (t + 1) b, ?_, by linarith [le_max_left (t + 1) b]⟩
        have hb_cl := openRange_subset_closedRange P k hb
        unfold ClosedInterval.toSet at hb_cl ⊢; simp only [Set.mem_ofPred_eq, hhi] at hb_cl ⊢
        exact ⟨hb_cl.1.trans (EReal.coe_le_coe_iff.mpr (le_max_right _ _)), le_top⟩
      | coe c =>
        rw [hhi, EReal.coe_lt_coe_iff] at ht
        refine ⟨c, ?_, ht⟩
        have hb_cl := openRange_subset_closedRange P k hb
        unfold ClosedInterval.toSet at hb_cl ⊢; simp only [Set.mem_ofPred_eq, hhi] at hb_cl ⊢
        exact ⟨hb_cl.1.trans hb_cl.2, le_rfl⟩
    obtain ⟨a, ha, hta⟩ := hex_a
    have hba : b < a := lt_of_le_of_lt (not_lt.mp htb) hta
    let z := (t + a) / 2
    exact ⟨z, mem_openRange_of_between_closedRange P k ha hb (Or.inr ⟨by dsimp [z]; linarith [not_lt.mp htb], by dsimp [z]; linarith⟩), by dsimp [z]; linarith⟩

/-- Any minimal cover S of a nonempty interval [a, b] by enlargedRanges P δ hδ (size τ = S.card)
can be enumerated by e : Fin τ ↪ Fin (P.numExtr + 1) such that:
(1) (P.closedRange (e i)).lo and (P.closedRange (e i)).hi are strictly increasing,
(2) every monotone word m : MonoWord n τ yields a feasible word fun i => e (m i),
(3) when τ ≥ 2, e 0 is the unique index in S covering a, and e (τ - 1) is the unique index covering b. -/
lemma exists_ordered_minCover_Icc (P : OddPosLeadPoly) {a b δ : ℝ} (_hab : a ≤ b) (hδ : 0 ≤ δ) :
    let τ := minCoverCount (enlargedRanges P δ hδ) (Set.Icc a b)
    ∃ e : Fin τ ↪ Fin (P.numExtr + 1),
      (∀ x ∈ Set.Icc a b, ∃ j : Fin τ, x ∈ (enlargedRanges P δ hδ (e j)).toSet) ∧
      StrictMono (fun j => (P.closedRange (e j)).lo) ∧
      StrictMono (fun j => (P.closedRange (e j)).hi) ∧
      StrictMono (fun j => (enlargedRanges P δ hδ (e j)).lo) ∧
      StrictMono (fun j => (enlargedRanges P δ hδ (e j)).hi) ∧
      (∀ j : Fin τ, a ∈ (enlargedRanges P δ hδ (e j)).toSet → j.1 = 0) ∧
      (∀ j : Fin τ, b ∈ (enlargedRanges P δ hδ (e j)).toSet → j.1 = τ - 1) ∧
      (∀ m : MonoWord n τ, IsFeasibleWord P (fun i => e (m.1 i))) := by
  intro τ
  have hcov_univ : IsIntervalCover (enlargedRanges P δ hδ) (Set.Icc a b) Finset.univ :=
    (Set.subset_univ _).trans (enlargedRanges_cover_univ P hδ)
  obtain ⟨S, hScard, hScov⟩ := exists_minCover (enlargedRanges P δ hδ) (Set.Icc a b) hcov_univ
  -- Key property of a minimal cover S on [a, b]: no interval's intersection with [a, b] is
  -- contained in another's!
  have hmin_S : ∀ k1 ∈ S, ∀ k2 ∈ S, k1 ≠ k2 →
      ¬ ((enlargedRanges P δ hδ k1).toSet ∩ Set.Icc a b ⊆ (enlargedRanges P δ hδ k2).toSet ∩ Set.Icc a b) := by
    intro k1 hk1 k2 hk2 hne hsub
    have hcov' : IsIntervalCover (enlargedRanges P δ hδ) (Set.Icc a b) (S.erase k1) := by
      intro x hx
      obtain ⟨k, hkS, hxk⟩ := Set.mem_iUnion₂.mp (hScov hx)
      by_cases hkk1 : k = k1
      · subst hkk1
        have hx2 := (hsub ⟨hxk, hx⟩).1
        exact Set.mem_iUnion₂.mpr ⟨k2, Finset.mem_erase.mpr ⟨hne.symm, hk2⟩, hx2⟩
      · exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_erase.mpr ⟨hkk1, hkS⟩, hxk⟩
    have hle : τ ≤ (S.erase k1).card :=
      minCoverCount_le_of_cover (enlargedRanges P δ hδ) (Set.Icc a b) hcov'
    have hlt : (S.erase k1).card < S.card := Finset.card_erase_lt_of_mem hk1
    omega
  -- Also: each k ∈ S meets [a, b] (otherwise erasing k still covers [a, b]).
  have hmeets : ∀ k ∈ S, ((enlargedRanges P δ hδ k).toSet ∩ Set.Icc a b).Nonempty := by
    intro k hk
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hcov' : IsIntervalCover (enlargedRanges P δ hδ) (Set.Icc a b) (S.erase k) := by
      intro x hx
      obtain ⟨k', hk'S, hxk'⟩ := Set.mem_iUnion₂.mp (hScov hx)
      have hne : k' ≠ k := by
        intro heq; subst heq
        have : x ∈ (enlargedRanges P δ hδ k').toSet ∩ Set.Icc a b := ⟨hxk', hx⟩
        rw [hemp] at this; exact this
      exact Set.mem_iUnion₂.mpr ⟨k', Finset.mem_erase.mpr ⟨hne, hk'S⟩, hxk'⟩
    have hle : τ ≤ (S.erase k).card := minCoverCount_le_of_cover (enlargedRanges P δ hδ) (Set.Icc a b) hcov'
    have hlt : (S.erase k).card < S.card := Finset.card_erase_lt_of_mem hk
    omega
  -- For distinct k1, k2 ∈ S, we CANNOT have both (enlarged k1).lo ≤ (enlarged k2).lo AND (enlarged k2).hi ≤ (enlarged k1).hi!
  -- Even sharper: on [a, b], clamp lo to max a lo and hi to min b hi!
  let lo' : Fin (P.numExtr + 1) → EReal := fun k => max (a : EReal) (enlargedRanges P δ hδ k).lo
  let hi' : Fin (P.numExtr + 1) → EReal := fun k => min (b : EReal) (enlargedRanges P δ hδ k).hi
  have hclamp_eq : ∀ k, (enlargedRanges P δ hδ k).toSet ∩ Set.Icc a b =
      { x : ℝ | lo' k ≤ (x : EReal) ∧ (x : EReal) ≤ hi' k } := by
    intro k; ext x
    simp only [Set.mem_inter_iff, ClosedInterval.toSet, Set.mem_ofPred_eq, Set.mem_Icc,
      lo', hi', max_le_iff, le_min_iff, EReal.coe_le_coe_iff]
    tauto
  -- Strict ordering: for k1 ≠ k2 in S, lo' k1 ≠ lo' k2 AND hi' k1 ≠ hi' k2, and lo' k1 < lo' k2 ↔ hi' k1 < hi' k2!
  have hlo'_ne : ∀ k1 ∈ S, ∀ k2 ∈ S, k1 ≠ k2 → lo' k1 ≠ lo' k2 := by
    intro k1 hk1 k2 hk2 hne heq
    rcases le_total (hi' k1) (hi' k2) with hle | hle
    · apply hmin_S k1 hk1 k2 hk2 hne
      rw [hclamp_eq, hclamp_eq]; intro x hx; exact ⟨heq ▸ hx.1, hx.2.trans hle⟩
    · apply hmin_S k2 hk2 k1 hk1 hne.symm
      rw [hclamp_eq, hclamp_eq]; intro x hx; exact ⟨heq.symm ▸ hx.1, hx.2.trans hle⟩
  have hlo'_iff_hi' : ∀ k1 ∈ S, ∀ k2 ∈ S, lo' k1 < lo' k2 → hi' k1 < hi' k2 := by
    intro k1 hk1 k2 hk2 hlt
    by_contra hle; push Not at hle
    have hne : k1 ≠ k2 := fun h => by subst h; exact lt_irrefl _ hlt
    apply hmin_S k2 hk2 k1 hk1 hne.symm
    rw [hclamp_eq, hclamp_eq]; intro x hx; exact ⟨(le_of_lt hlt).trans hx.1, hx.2.trans hle⟩
  -- Enumerate S in strictly increasing order of lo' via Finset.orderEmbOfFin!
  let L : Finset EReal := S.image lo'
  have hLcard : L.card = τ := by
    rw [Finset.card_image_of_injOn (fun k1 hk1 k2 hk2 heq => by
      by_contra hne; exact hlo'_ne k1 hk1 k2 hk2 hne heq), hScard]
  let embL : Fin τ ↪o EReal := L.orderEmbOfFin hLcard
  have hex_k : ∀ j : Fin τ, ∃ k ∈ S, lo' k = embL j := fun j =>
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem L hLcard j)
  choose ef hefS heflo using hex_k
  have hef_inj : Function.Injective ef := by
    intro j1 j2 heq
    have h1 : embL j1 = embL j2 := by rw [← heflo j1, ← heflo j2, heq]
    exact embL.injective h1
  let e : Fin τ ↪ Fin (P.numExtr + 1) := ⟨ef, hef_inj⟩
  have he_surj : ∀ k ∈ S, ∃ j : Fin τ, e j = k := by
    intro k hk
    have hmem : lo' k ∈ L := Finset.mem_image_of_mem lo' hk
    have hmem_range : lo' k ∈ Set.range embL := by
      rw [Finset.range_orderEmbOfFin L hLcard]; exact hmem
    obtain ⟨j, hj⟩ := hmem_range
    refine ⟨j, ?_⟩
    by_contra hne
    exact hlo'_ne (e j) (hefS j) k hk hne (by dsimp [e]; rw [heflo j, hj])
  have hstrict_lo' : StrictMono (fun j => lo' (e j)) := fun j1 j2 hlt => by
    dsimp [e]; rw [heflo j1, heflo j2]; exact embL.strictMono hlt
  have hstrict_hi' : StrictMono (fun j => hi' (e j)) := fun j1 j2 hlt =>
    hlo'_iff_hi' (e j1) (hefS j1) (e j2) (hefS j2) (hstrict_lo' hlt)
  -- Helper: from lo' (e j1) < lo' (e j2), deduce (enlarged (e j1)).lo < (enlarged (e j2)).lo!
  have hstrict_enl_lo : StrictMono (fun j => (enlargedRanges P δ hδ (e j)).lo) := by
    intro j1 j2 hlt
    have h1 := hstrict_lo' hlt
    dsimp only [lo'] at h1
    by_contra hle; push Not at hle
    have : max (a : EReal) (enlargedRanges P δ hδ (e j2)).lo ≤ max (a : EReal) (enlargedRanges P δ hδ (e j1)).lo :=
      max_le_max_left _ hle
    exact not_lt_of_ge this h1
  have hstrict_enl_hi : StrictMono (fun j => (enlargedRanges P δ hδ (e j)).hi) := by
    intro j1 j2 hlt
    have h1 := hstrict_hi' hlt
    dsimp only [hi'] at h1
    by_contra hle; push Not at hle
    have : min (b : EReal) (enlargedRanges P δ hδ (e j2)).hi ≤ min (b : EReal) (enlargedRanges P δ hδ (e j1)).hi :=
      min_le_min_left _ hle
    exact not_lt_of_ge this h1
  -- Deduce StrictMono for un-enlarged closedRange lo and hi!
  have hstrict_lo : StrictMono (fun j => (P.closedRange (e j)).lo) := by
    intro j1 j2 hlt
    have h1 := hstrict_enl_lo hlt
    dsimp only [enlargedRanges, ClosedInterval.enlarge] at h1
    cases hA : (P.closedRange (e j1)).lo using EReal.rec <;>
      cases hB : (P.closedRange (e j2)).lo using EReal.rec <;>
      simp only [hA, hB] at h1 ⊢
    · exact absurd h1 (lt_irrefl _)
    · exact EReal.bot_lt_coe _
    · exact bot_lt_top
    · exact absurd h1 (not_lt_of_ge bot_le)
    · change ((_ - δ : ℝ) : EReal) < ((_ - δ : ℝ) : EReal) at h1
      rw [EReal.coe_lt_coe_iff] at h1
      exact EReal.coe_lt_coe_iff.mpr (by linarith)
    · exact EReal.coe_lt_top _
    · exact absurd h1 (not_lt_of_ge bot_le)
    · exact absurd h1 (not_lt_of_ge le_top)
    · exact absurd h1 (lt_irrefl _)
  have hstrict_hi : StrictMono (fun j => (P.closedRange (e j)).hi) := by
    intro j1 j2 hlt
    have h1 := hstrict_enl_hi hlt
    dsimp only [enlargedRanges, ClosedInterval.enlarge] at h1
    cases hA : (P.closedRange (e j1)).hi using EReal.rec <;>
      cases hB : (P.closedRange (e j2)).hi using EReal.rec <;>
      simp only [hA, hB] at h1 ⊢
    · exact absurd h1 (lt_irrefl _)
    · exact EReal.bot_lt_coe _
    · exact bot_lt_top
    · exact absurd h1 (not_lt_of_ge bot_le)
    · change ((_ + δ : ℝ) : EReal) < ((_ + δ : ℝ) : EReal) at h1
      rw [EReal.coe_lt_coe_iff] at h1
      exact EReal.coe_lt_coe_iff.mpr (by linarith)
    · exact EReal.coe_lt_top _
    · exact absurd h1 (not_lt_of_ge bot_le)
    · exact absurd h1 (not_lt_of_ge le_top)
    · exact absurd h1 (lt_irrefl _)
  -- Unique endpoints a and b:
  have ha_uniq : ∀ j : Fin τ, a ∈ (enlargedRanges P δ hδ (e j)).toSet → j.1 = 0 := by
    intro j haj
    by_contra hj0
    have h0_lt : (⟨0, by have := j.2; omega⟩ : Fin τ) < j := Fin.mk_lt_mk.mpr (by omega)
    have hlo_lt := hstrict_lo' h0_lt
    have hlo_j : lo' (e j) = (a : EReal) := max_eq_left haj.1
    dsimp only [lo'] at hlo_lt hlo_j
    rw [hlo_j] at hlo_lt
    exact not_lt_of_ge (le_max_left (a : EReal) _) hlo_lt
  have hb_uniq : ∀ j : Fin τ, b ∈ (enlargedRanges P δ hδ (e j)).toSet → j.1 = τ - 1 := by
    intro j hbj
    by_contra hjl
    have hlt_last : j < (⟨τ - 1, by have := j.2; omega⟩ : Fin τ) := Fin.mk_lt_mk.mpr (by have := j.2; omega)
    have hhi_lt := hstrict_hi' hlt_last
    have hhi_j : hi' (e j) = (b : EReal) := min_eq_left hbj.2
    dsimp only [hi'] at hhi_lt hhi_j
    rw [hhi_j] at hhi_lt
    exact not_lt_of_ge (min_le_left (b : EReal) _) hhi_lt
  -- Construct strictly increasing y_base : Fin τ → ℝ with y_base j ∈ openRange P (e j)!
  have hex_ybase : ∃ y_base : Fin τ → ℝ, StrictMono y_base ∧ ∀ j : Fin τ, y_base j ∈ openRange P (e j) := by
    have hrec : ∀ m : ℕ, (hm : m ≤ τ) →
        ∃ f : Fin m → ℝ, StrictMono f ∧ ∀ i : Fin m, f i ∈ openRange P (e ⟨i.1, by omega⟩) := by
      intro m
      induction m with
      | zero => intro _; exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
      | succ m ih =>
        intro hm
        obtain ⟨f, hf_mono, hf_mem⟩ := ih (by omega)
        by_cases hm0 : m = 0
        · subst hm0
          have hhi_gt : ((-1 : ℝ) : EReal) < (P.closedRange (e ⟨0, hm⟩)).hi ∨
              ∃ t : ℝ, (t : EReal) < (P.closedRange (e ⟨0, hm⟩)).hi := by
            right
            obtain ⟨x, hx, _⟩ := hmeets (e ⟨0, hm⟩) (hefS ⟨0, hm⟩)
            -- Any point in openRange P (e ⟨0, hm⟩) is < hi!
            -- Even simpler: pick any y0 ∈ openRange P (e ⟨0, hm⟩) directly!
            cases hhi : (P.closedRange (e ⟨0, hm⟩)).hi using EReal.rec with
            | bot =>
              exfalso
              -- impossible since openRange is nonempty; use hx!
              unfold enlargedRanges ClosedInterval.enlarge ClosedInterval.toSet at hx
              simp only [Set.mem_ofPred_eq, hhi] at hx
              exact not_le_of_gt (EReal.bot_lt_coe x) hx.2
            | top => exact ⟨0, EReal.coe_lt_top 0⟩
            | coe c => exact ⟨c - 1, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
          have hex0 : ∃ y0 ∈ openRange P (e ⟨0, hm⟩), True := by
            rcases hhi_gt with h | ⟨t, ht⟩
            · obtain ⟨y0, hy0, _⟩ := exists_mem_openRange_gt P (e ⟨0, hm⟩) h
              exact ⟨y0, hy0, trivial⟩
            · obtain ⟨y0, hy0, _⟩ := exists_mem_openRange_gt P (e ⟨0, hm⟩) ht
              exact ⟨y0, hy0, trivial⟩
          obtain ⟨y0, hy0, _⟩ := hex0
          refine ⟨fun _ => y0, fun i j hij => by omega, fun i => ?_⟩
          have hi0 : i.1 = 0 := by omega
          simpa [hi0] using hy0
        · let prev : Fin m := ⟨m - 1, by omega⟩
          have hprev_cl : f prev ∈ (P.closedRange (e ⟨m - 1, by omega⟩)).toSet :=
            openRange_subset_closedRange P _ (hf_mem prev)
          have hprev_lt_hi : (f prev : EReal) < (P.closedRange (e ⟨m, hm⟩)).hi :=
            lt_of_le_of_lt hprev_cl.2 (hstrict_hi (Fin.mk_lt_mk.mpr (by omega)))
          obtain ⟨y_new, hy_mem, hy_gt⟩ := exists_mem_openRange_gt P (e ⟨m, hm⟩) hprev_lt_hi
          refine ⟨Fin.snoc f y_new, ?_, ?_⟩
          · intro i j hij
            by_cases hj : j.1 < m
            · have hi : i.1 < m := lt_trans hij hj
              rw [show i = Fin.castSucc ⟨i.1, hi⟩ from Fin.ext rfl,
                show j = Fin.castSucc ⟨j.1, hj⟩ from Fin.ext rfl,
                Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact hf_mono (Fin.mk_lt_mk.mpr hij)
            · have hij' : i.1 < j.1 := hij
              have hjeq : j = Fin.last m := Fin.ext (by have := j.2; dsimp [Fin.last]; omega)
              have hi : i.1 < m := by have := i.2; have := j.2; omega
              rw [hjeq, Fin.snoc_last, show i = Fin.castSucc ⟨i.1, hi⟩ from Fin.ext rfl, Fin.snoc_castSucc]
              have hle : f ⟨i.1, hi⟩ ≤ f prev := hf_mono.monotone (Fin.mk_le_mk.mpr (show i.1 ≤ m - 1 by omega))
              linarith
          · intro i
            by_cases hi : i.1 < m
            · rw [show i = Fin.castSucc ⟨i.1, hi⟩ from Fin.ext rfl, Fin.snoc_castSucc]
              exact hf_mem ⟨i.1, hi⟩
            · have hieq_val : i.1 = m := by have := i.2; omega
              rw [show i = Fin.last m from Fin.ext hieq_val, Fin.snoc_last]
              have hieq : (⟨i.1, by omega⟩ : Fin τ) = ⟨m, hm⟩ := Fin.ext hieq_val
              exact hieq ▸ hy_mem
    exact hrec τ le_rfl
  obtain ⟨y_base, hy_strict, hy_mem⟩ := hex_ybase
  refine ⟨e, ?_, hstrict_lo, hstrict_hi, hstrict_enl_lo, hstrict_enl_hi, ha_uniq, hb_uniq, ?_⟩
  · intro x hx
    obtain ⟨k, hkS, hxk⟩ := Set.mem_iUnion₂.mp (hScov hx)
    obtain ⟨j, rfl⟩ := he_surj k hkS
    exact ⟨j, hxk⟩
  · intro m
    refine ⟨fun i => y_base (m.1 i), fun i j hij => hy_strict.monotone (m.2 hij),
      fun i => hy_mem (m.1 i), fun i j heq => congrArg e (hy_strict.injective heq)⟩

/-! ### §5 Eq. (4): Operator-Norm Ball Error Curve -/

/-- §5 Eq. (4) of MATRIX-POLYNOMIAL.md:
On the operator-norm closed ball of radius R > 0 in HermitianMat 𝕜 n, for any δ ≥ 0 and j ≥ 1,
W (compOutputs P) (Metric.closedBall 0 R) j ≤ δ ↔ Nat.choose (n + tauBall P R δ hδ - 1) n ≤ j. -/
theorem W_le_iff_ball (P : OddPosLeadPoly) {R δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ)
    {j : ℕ} (hj : 1 ≤ j) :
    W (compOutputs (𝕜 := 𝕜) (n := n) P) (Metric.closedBall 0 R) j ≤ δ ↔
      Nat.choose (n + tauBall P R δ hδ - 1) n ≤ j := by
  let K : Set (HermitianMat 𝕜 n) := Metric.closedBall 0 R
  have hK_comp : IsCompact K := isCompact_closedBall 0 R
  have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self (le_of_lt hR)⟩
  rw [W_le_iff_closed_nbhd_cover (compOutputs P) hK_comp hK_ne hj δ]
  let τ := tauBall P R δ hδ
  have hτ_pos : 0 < τ := tauBall_pos P hR hδ
  have hcov_univ : IsIntervalCover (enlargedRanges P δ hδ) (Set.Icc (-R) R) Finset.univ :=
    (Set.subset_univ _).trans (enlargedRanges_cover_univ P hδ)
  constructor
  · -- Lower bound: T covers K ⇒ Nat.choose (n + τ - 1) n ≤ T.card ≤ j!
    rintro ⟨T, _, hTcard, hTcov⟩
    obtain ⟨z, hz_strict, hz_mem, hz_sep, _, _⟩ :=
      greedy_witnesses_Icc (enlargedRanges P δ hδ) (by linarith : -R ≤ R) hcov_univ
    -- For each m : MonoWord n τ, build Y_m = diag (z ∘ m) ∈ K!
    let Yof : MonoWord n τ → HermitianMat 𝕜 n := fun m => HermitianMat.diag (fun i => z (m.1 i))
    have hYof_mem : ∀ m : MonoWord n τ, Yof m ∈ K := by
      intro m
      rw [Metric.mem_closedBall, Subtype.dist_eq, show (0 : HermitianMat 𝕜 n).1 = 0 from rfl, dist_zero_right,
        HermitianMat.opNorm_le_iff _ (le_of_lt hR)]
      intro i
      rw [show HermitianMat.sortedEig (Yof m) = fun k => z (m.1 k) from
        HermitianMat.sortedEig_diag (fun a b hab => hz_strict.monotone (m.2 hab))]
      have hzm := hz_mem (m.1 i)
      exact abs_le.mpr ⟨hzm.1, hzm.2⟩
    -- Map each m : MonoWord n τ to a covering c ∈ T; prove injectivity!
    have hex_c : ∀ m : MonoWord n τ, ∃ c ∈ T, strategyErr (compOutputs P) c (Yof m) ≤ δ := by
      intro m
      obtain ⟨c, hcT, herr⟩ := Set.mem_iUnion₂.mp (hTcov (hYof_mem m))
      exact ⟨c, hcT, herr⟩
    choose cf hcfT hcfErr using hex_c
    have hcf_inj : Function.Injective cf := by
      intro m1 m2 heq
      apply Subtype.ext; funext i
      have h1 := sortedEig_mem_enlarge_of_strategyErr_le P (cf m1) hδ (hcfErr m1) i
      have h2 := sortedEig_mem_enlarge_of_strategyErr_le P (cf m2) hδ (hcfErr m2) i
      rw [← heq] at h2
      rw [show HermitianMat.sortedEig (Yof m1) = fun k => z (m1.1 k) from
        HermitianMat.sortedEig_diag (fun a b hab => hz_strict.monotone (m1.2 hab))] at h1
      rw [show HermitianMat.sortedEig (Yof m2) = fun k => z (m2.1 k) from
        HermitianMat.sortedEig_diag (fun a b hab => hz_strict.monotone (m2.2 hab))] at h2
      exact hz_sep (componentWord P (cf m1) i) (m1.1 i) (m2.1 i) h1 h2
    have hcard_le : Nat.card (MonoWord n τ) ≤ T.card := by
      have h1 : Fintype.card (MonoWord n τ) ≤ Fintype.card { c // c ∈ T } :=
        Fintype.card_le_of_injective (fun m => ⟨cf m, hcfT m⟩)
          (fun m1 m2 h => hcf_inj (congrArg Subtype.val h))
      rw [Nat.card_eq_fintype_card]; rwa [Fintype.card_coe] at h1
    rw [card_monoWord n τ hτ_pos] at hcard_le
    exact hcard_le.trans hTcard
  · -- Upper bound: Nat.choose (n + τ - 1) n ≤ j ⇒ build menu T of size Nat.choose (n + τ - 1) n!
    intro hj_ge
    obtain ⟨e, he_cov, hlo, hhi, henllo, henhi, _, _, hfeas⟩ :=
      exists_ordered_minCover_Icc (n := n) P (by linarith : -R ≤ R) hδ
    have hex_c : ∀ m : MonoWord n τ,
        ∃ c : ConnectedComponents (robustLocus (matPoly (𝕜 := 𝕜) (n := n) P)),
          componentWord P c = fun i => e (m.1 i) := fun m => by
      obtain ⟨c, hc⟩ := (componentWord_bijective (𝕜 := 𝕜) (n := n) P).2 ⟨fun i => e (m.1 i), hfeas m⟩
      exact ⟨c, congrArg Subtype.val hc⟩
    choose cm hcm using hex_c
    classical
    let T : Finset (ConnectedComponents (robustLocus (matPoly (𝕜 := 𝕜) (n := n) P))) :=
      Finset.univ.image cm
    have hT_ne : T.Nonempty := by
      have hm0 : MonoWord n τ := ⟨fun _ => ⟨0, hτ_pos⟩, fun _ _ _ => le_rfl⟩
      exact ⟨cm hm0, Finset.mem_image_of_mem cm (Finset.mem_univ hm0)⟩
    have hT_card : T.card ≤ j := by
      calc T.card ≤ (Finset.univ : Finset (MonoWord n τ)).card := Finset.card_image_le
        _ = Nat.card (MonoWord n τ) := by rw [Nat.card_eq_fintype_card, Finset.card_univ]
        _ = Nat.choose (n + τ - 1) n := card_monoWord n τ hτ_pos
        _ ≤ j := hj_ge
    refine ⟨T, hT_ne, hT_card, fun Y hY => ?_⟩
    rw [Metric.mem_closedBall, Subtype.dist_eq, show (0 : HermitianMat 𝕜 n).1 = 0 from rfl, dist_zero_right,
      HermitianMat.opNorm_le_iff _ (le_of_lt hR)] at hY
    have hv_ex : ∀ i : Fin n, ∃ a : Fin τ,
        HermitianMat.sortedEig Y i ∈ (enlargedRanges P δ hδ (e a)).toSet := fun i =>
      he_cov (HermitianMat.sortedEig Y i) (abs_le.mp (hY i))
    choose v hv using hv_ex
    obtain ⟨m, hm_mem⟩ := mem_sorted_word_of_monotone_intervals
      (fun a => enlargedRanges P δ hδ (e a)) henllo.monotone henhi.monotone
      (HermitianMat.sortedEig_monotone Y) hv
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨cm m, Finset.mem_image_of_mem cm (Finset.mem_univ m), ?_⟩
    refine strategyErr_le_of_monotone_enlarge P (cm m) ?_ ?_ hδ ?_
    · intro i1 i2 h12; rw [hcm m]; exact hlo.monotone (m.2 h12)
    · intro i1 i2 h12; rw [hcm m]; exact hhi.monotone (m.2 h12)
    · intro i; rw [hcm m]; exact hm_mem i

/-! ### §5 Eq. (5): Operator-Norm Sphere Error Curve -/

/-- §5 Eq. (5) of MATRIX-POLYNOMIAL.md (case τ ≥ 2):
On the operator-norm sphere of radius R > 0 in HermitianMat 𝕜 n (with n ≥ 1),
when τ = tauBall P R δ hδ ≥ 2, for any j ≥ 1:
W (compOutputs P) (Metric.sphere 0 R) j ≤ δ ↔
  Nat.choose (n + τ - 1) n - Nat.choose (n + τ - 3) n ≤ j. -/
theorem W_le_iff_sphere_of_two_le (P : OddPosLeadPoly) (hn : 1 ≤ n) {R δ : ℝ}
    (hR : 0 < R) (hδ : 0 ≤ δ) (hτ2 : 2 ≤ tauBall P R δ hδ) {j : ℕ} (hj : 1 ≤ j) :
    W (compOutputs (𝕜 := 𝕜) (n := n) P) (Metric.sphere 0 R) j ≤ δ ↔
      Nat.choose (n + tauBall P R δ hδ - 1) n - Nat.choose (n + tauBall P R δ hδ - 3) n ≤ j := by
  let K : Set (HermitianMat 𝕜 n) := Metric.sphere 0 R
  have hK_comp : IsCompact K := isCompact_sphere 0 R
  have hK_ne : K.Nonempty := by
    refine ⟨HermitianMat.diag (fun _ => R), ?_⟩
    rw [Metric.mem_sphere, Subtype.dist_eq, show (0 : HermitianMat 𝕜 n).1 = 0 from rfl, dist_zero_right]
    apply le_antisymm
    · rw [HermitianMat.opNorm_le_iff _ (le_of_lt hR)]
      intro i; rw [HermitianMat.sortedEig_diag monotone_const]; simp [abs_of_pos hR]
    · by_contra hlt; push Not at hlt
      have h1 := (HermitianMat.opNorm_le_iff (HermitianMat.diag (𝕜 := 𝕜) (fun _ : Fin n => R)) (norm_nonneg _)).mp le_rfl ⟨0, hn⟩
      rw [HermitianMat.sortedEig_diag monotone_const, abs_of_pos hR] at h1
      linarith
  rw [W_le_iff_closed_nbhd_cover (compOutputs P) hK_comp hK_ne hj δ]
  let τ := tauBall P R δ hδ
  have hτ_pos : 0 < τ := by omega
  have hcov_univ : IsIntervalCover (enlargedRanges P δ hδ) (Set.Icc (-R) R) Finset.univ :=
    (Set.subset_univ _).trans (enlargedRanges_cover_univ P hδ)
  constructor
  · -- Lower bound using SphereMonoWord n τ (by omega : 1 ≤ τ)
    rintro ⟨T, _, hTcard, hTcov⟩
    obtain ⟨z, hz_strict, hz_mem, hz_sep, hz0, hzlast⟩ :=
      greedy_witnesses_Icc (enlargedRanges P δ hδ) (by linarith : -R ≤ R) hcov_univ
    let Yof : SphereMonoWord n τ (by omega : 1 ≤ τ) → HermitianMat 𝕜 n :=
      fun m => HermitianMat.diag (fun i => z (m.1.1 i))
    have hYof_mem : ∀ m : SphereMonoWord n τ (by omega : 1 ≤ τ), Yof m ∈ K := by
      intro m
      rw [Metric.mem_sphere, Subtype.dist_eq, show (0 : HermitianMat 𝕜 n).1 = 0 from rfl, dist_zero_right]
      have hsorted : HermitianMat.sortedEig (Yof m) = fun k => z (m.1.1 k) :=
        HermitianMat.sortedEig_diag (fun a b hab => hz_strict.monotone (m.1.2 hab))
      apply le_antisymm
      · rw [HermitianMat.opNorm_le_iff _ (le_of_lt hR)]
        intro i; rw [hsorted]; exact abs_le.mpr (hz_mem (m.1.1 i))
      · have hle_all := (HermitianMat.opNorm_le_iff (Yof m) (norm_nonneg _)).mp le_rfl
        rcases m.2 with h0 | hlast
        · obtain ⟨i0, hi0⟩ := h0
          have h1 := hle_all i0
          rw [hsorted] at h1; dsimp only at h1; rw [hi0, hz0 hτ_pos, abs_neg, abs_of_pos hR] at h1
          exact h1
        · obtain ⟨il, hil⟩ := hlast
          have h1 := hle_all il
          rw [hsorted] at h1; dsimp only at h1; rw [hil, hzlast hτ2, abs_of_pos hR] at h1
          exact h1
    have hex_c : ∀ m : SphereMonoWord n τ (by omega : 1 ≤ τ), ∃ c ∈ T, strategyErr (compOutputs P) c (Yof m) ≤ δ := by
      intro m
      obtain ⟨c, hcT, herr⟩ := Set.mem_iUnion₂.mp (hTcov (hYof_mem m))
      exact ⟨c, hcT, herr⟩
    choose cf hcfT hcfErr using hex_c
    have hcf_inj : Function.Injective cf := by
      intro m1 m2 heq
      apply Subtype.ext; apply Subtype.ext; funext i
      have h1 := sortedEig_mem_enlarge_of_strategyErr_le P (cf m1) hδ (hcfErr m1) i
      have h2 := sortedEig_mem_enlarge_of_strategyErr_le P (cf m2) hδ (hcfErr m2) i
      rw [← heq] at h2
      rw [show HermitianMat.sortedEig (Yof m1) = fun k => z (m1.1.1 k) from
        HermitianMat.sortedEig_diag (fun a b hab => hz_strict.monotone (m1.1.2 hab))] at h1
      rw [show HermitianMat.sortedEig (Yof m2) = fun k => z (m2.1.1 k) from
        HermitianMat.sortedEig_diag (fun a b hab => hz_strict.monotone (m2.1.2 hab))] at h2
      exact hz_sep (componentWord P (cf m1) i) (m1.1.1 i) (m2.1.1 i) h1 h2
    have hcard_le : Nat.card (SphereMonoWord n τ (by omega : 1 ≤ τ)) ≤ T.card := by
      have h1 : Fintype.card (SphereMonoWord n τ (by omega : 1 ≤ τ)) ≤ Fintype.card { c // c ∈ T } :=
        Fintype.card_le_of_injective (fun m => ⟨cf m, hcfT m⟩)
          (fun m1 m2 h => hcf_inj (congrArg Subtype.val h))
      rw [Nat.card_eq_fintype_card]; rwa [Fintype.card_coe] at h1
    rw [card_sphereMonoWord n τ hτ2] at hcard_le
    exact hcard_le.trans hTcard
  · -- Upper bound using SphereMonoWord n τ (by omega : 1 ≤ τ)
    intro hj_ge
    obtain ⟨e, he_cov, hlo, hhi, henllo, henhi, ha_uniq, hb_uniq, hfeas⟩ :=
      exists_ordered_minCover_Icc (n := n) P (by linarith : -R ≤ R) hδ
    have hex_c : ∀ m : SphereMonoWord n τ (by omega : 1 ≤ τ),
        ∃ c : ConnectedComponents (robustLocus (matPoly (𝕜 := 𝕜) (n := n) P)),
          componentWord P c = fun i => e (m.1.1 i) := fun m => by
      obtain ⟨c, hc⟩ := (componentWord_bijective (𝕜 := 𝕜) (n := n) P).2 ⟨fun i => e (m.1.1 i), hfeas m.1⟩
      exact ⟨c, congrArg Subtype.val hc⟩
    choose cm hcm using hex_c
    classical
    let T : Finset (ConnectedComponents (robustLocus (matPoly (𝕜 := 𝕜) (n := n) P))) :=
      Finset.univ.image cm
    have hT_ne : T.Nonempty := by
      have hm0 : SphereMonoWord n τ (by omega : 1 ≤ τ) :=
        ⟨⟨fun _ => ⟨0, hτ_pos⟩, fun _ _ _ => le_rfl⟩, Or.inl ⟨⟨0, hn⟩, rfl⟩⟩
      exact ⟨cm hm0, Finset.mem_image_of_mem cm (Finset.mem_univ hm0)⟩
    have hT_card : T.card ≤ j := by
      calc T.card ≤ (Finset.univ : Finset (SphereMonoWord n τ (by omega : 1 ≤ τ))).card := Finset.card_image_le
        _ = Nat.card (SphereMonoWord n τ (by omega : 1 ≤ τ)) := by rw [Nat.card_eq_fintype_card, Finset.card_univ]
        _ = Nat.choose (n + τ - 1) n - Nat.choose (n + τ - 3) n := card_sphereMonoWord n τ hτ2
        _ ≤ j := hj_ge
    refine ⟨T, hT_ne, hT_card, fun Y hY => ?_⟩
    rw [Metric.mem_sphere, Subtype.dist_eq, show (0 : HermitianMat 𝕜 n).1 = 0 from rfl, dist_zero_right] at hY
    have hY_le : ∀ i : Fin n, |HermitianMat.sortedEig Y i| ≤ R :=
      (HermitianMat.opNorm_le_iff Y (le_of_lt hR)).mp (le_of_eq hY)
    have hY_att : ∃ i : Fin n, HermitianMat.sortedEig Y i = -R ∨ HermitianMat.sortedEig Y i = R := by
      by_contra hall; push Not at hall
      let S_abs : Finset ℝ := Finset.univ.image (fun i : Fin n => |HermitianMat.sortedEig Y i|)
      have hS_ne : S_abs.Nonempty := Finset.image_nonempty.mpr ⟨(⟨0, hn⟩ : Fin n), Finset.mem_univ _⟩
      let M := S_abs.max' hS_ne
      have hM_lt : M < R := by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.max'_mem S_abs hS_ne)
        change S_abs.max' hS_ne < R
        rw [← hi]
        have hle := hY_le i
        have hne1 := (hall i).1
        have hne2 := (hall i).2
        rcases le_or_gt 0 (HermitianMat.sortedEig Y i) with hpos | hneg
        · rw [abs_of_nonneg hpos] at hle ⊢; exact lt_of_le_of_ne hle hne2
        · rw [abs_of_neg hneg] at hle ⊢
          exact lt_of_le_of_ne hle (fun h => hne1 (by linarith))
      have hM_nonneg : 0 ≤ M :=
        le_trans (abs_nonneg _) (Finset.le_max' S_abs _ (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))))
      have hnorm_le : ‖Y.1‖ ≤ M :=
        (HermitianMat.opNorm_le_iff Y hM_nonneg).mpr fun i =>
          Finset.le_max' S_abs _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      linarith
    have hv_ex : ∀ i : Fin n, ∃ a : Fin τ,
        HermitianMat.sortedEig Y i ∈ (enlargedRanges P δ hδ (e a)).toSet := fun i =>
      he_cov (HermitianMat.sortedEig Y i) (abs_le.mp (hY_le i))
    choose v hv using hv_ex
    obtain ⟨m, hm_mem⟩ := mem_sorted_word_of_monotone_intervals
      (fun a => enlargedRanges P δ hδ (e a)) henllo.monotone henhi.monotone
      (HermitianMat.sortedEig_monotone Y) hv
    have hm_sphere : (∃ i : Fin n, m.1 i = ⟨0, Nat.lt_of_lt_of_le (by decide) hτ2⟩) ∨ (∃ i : Fin n, m.1 i = ⟨τ - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hτ2) zero_lt_one⟩) := by
      obtain ⟨i0, hi0⟩ := hY_att
      rcases hi0 with hneg | hpos
      · left
        have h0_eq : HermitianMat.sortedEig Y ⟨0, hn⟩ = -R := by
          have h1 := HermitianMat.sortedEig_monotone Y (show (⟨0, hn⟩ : Fin n) ≤ i0 from Fin.mk_le_mk.mpr (Nat.zero_le i0.1))
          have h2 := (abs_le.mp (hY_le ⟨0, hn⟩)).1
          linarith
        have hmem0 : -R ∈ (enlargedRanges P δ hδ (e (m.1 ⟨0, hn⟩))).toSet := by
          have h := hm_mem ⟨0, hn⟩; rw [h0_eq] at h; exact h
        exact ⟨⟨0, hn⟩, Fin.ext (ha_uniq (m.1 ⟨0, hn⟩) hmem0)⟩
      · right
        have hl_eq : HermitianMat.sortedEig Y ⟨n - 1, by omega⟩ = R := by
          have h1 := HermitianMat.sortedEig_monotone Y (show i0 ≤ ⟨n - 1, by omega⟩ from Fin.mk_le_mk.mpr (by have := i0.2; omega))
          have h2 := (abs_le.mp (hY_le ⟨n - 1, by omega⟩)).2
          linarith
        have hmeml : R ∈ (enlargedRanges P δ hδ (e (m.1 ⟨n - 1, by omega⟩))).toSet := by
          have h := hm_mem ⟨n - 1, by omega⟩; rw [hl_eq] at h; exact h
        exact ⟨⟨n - 1, by omega⟩, Fin.ext (hb_uniq (m.1 ⟨n - 1, by omega⟩) hmeml)⟩
    let ms : SphereMonoWord n τ (by omega : 1 ≤ τ) := ⟨m, hm_sphere⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨cm ms, Finset.mem_image_of_mem cm (Finset.mem_univ ms), ?_⟩
    refine strategyErr_le_of_monotone_enlarge P (cm ms) ?_ ?_ hδ ?_
    · intro i1 i2 h12; rw [hcm ms]; exact hlo.monotone (m.2 h12)
    · intro i1 i2 h12; rw [hcm ms]; exact hhi.monotone (m.2 h12)
    · intro i; rw [hcm ms]; exact hm_mem i

/-- §5 Eq. (5) (case τ = 1): when tauBall P R δ hδ = 1, a single strategy suffices on the sphere. -/
theorem W_le_sphere_of_tau_eq_one (P : OddPosLeadPoly) (hn : 1 ≤ n) {R δ : ℝ}
    (hR : 0 < R) (hδ : 0 ≤ δ) (hτ1 : tauBall P R δ hδ = 1) {j : ℕ} (hj : 1 ≤ j) :
    W (compOutputs (𝕜 := 𝕜) (n := n) P) (Metric.sphere 0 R) j ≤ δ := by
  have hball : W (compOutputs (𝕜 := 𝕜) (n := n) P) (Metric.closedBall 0 R) j ≤ δ := by
    rw [W_le_iff_ball P hR hδ hj, hτ1]
    simp [hj]
  have hK_comp : IsCompact (Metric.sphere (0 : HermitianMat 𝕜 n) R) := isCompact_sphere 0 R
  have hK_ne : (Metric.sphere (0 : HermitianMat 𝕜 n) R).Nonempty := by
    refine ⟨HermitianMat.diag (fun _ => R), ?_⟩
    rw [Metric.mem_sphere, Subtype.dist_eq, show (0 : HermitianMat 𝕜 n).1 = 0 from rfl, dist_zero_right]
    apply le_antisymm
    · rw [HermitianMat.opNorm_le_iff _ (le_of_lt hR)]
      intro i; rw [HermitianMat.sortedEig_diag monotone_const]; simp [abs_of_pos hR]
    · by_contra hlt; push Not at hlt
      have h1 := (HermitianMat.opNorm_le_iff (HermitianMat.diag (𝕜 := 𝕜) (fun _ : Fin n => R)) (norm_nonneg _)).mp le_rfl ⟨0, hn⟩
      rw [HermitianMat.sortedEig_diag monotone_const, abs_of_pos hR] at h1
      linarith
  rw [W_le_iff_closed_nbhd_cover (compOutputs P) hK_comp hK_ne hj δ]
  rw [W_le_iff_closed_nbhd_cover (compOutputs P) (isCompact_closedBall 0 R)
    ⟨0, Metric.mem_closedBall_self (le_of_lt hR)⟩ hj δ] at hball
  obtain ⟨T, hTne, hTcard, hTcov⟩ := hball
  exact ⟨T, hTne, hTcard, Metric.sphere_subset_closedBall.trans hTcov⟩

/-! ### §4 Cubic Model: n + 1 Private Unit Schatten t-Norm Targets -/

/-- The Schatten t-norm of a Hermitian matrix (for 1 ≤ t): (∑_i |λ_i|^t)^(1/t). -/
noncomputable def schattenNorm (t : ℝ) (Y : HermitianMat 𝕜 n) : ℝ :=
  (∑ i : Fin n, |HermitianMat.sortedEig Y i| ^ t) ^ (1 / t)

/-- §4 of MATRIX-POLYNOMIAL.md:
For the cubic polynomial p(u) = u^3 - 3a^2 u with a > 0, b = 2a^3, and 1 ≤ t,
whenever 0 < b < n^(-1/t) (with n ≥ 1), there exist n + 1 distinct targets Y_0, ..., Y_n
on the unit Schatten t-norm sphere, each belonging to a distinct closed component output
such that no single component output contains two of them (all n + 1 are indispensable). -/
theorem cubic_private_schatten_targets {a t : ℝ} (ha : 0 < a) (ht : 1 ≤ t) (hn : 1 ≤ n)
    (hb : 2 * a ^ 3 < (n : ℝ) ^ (-(1 / t))) :
    let P := OddPosLeadPoly.cubicPoly a
    let _r := (n : ℝ) ^ (-(1 / t))
    ∃ (Y : Fin (n + 1) → HermitianMat 𝕜 n),
      (∀ k : Fin (n + 1), schattenNorm t (Y k) = 1) ∧
      (∀ k : Fin (n + 1), ∃ c : ConnectedComponents (robustLocus (matPoly (𝕜 := 𝕜) (n := n) P)),
        Y k ∈ closedAttainable (compOutputs P) c) ∧
      (∀ (c : ConnectedComponents (robustLocus (matPoly (𝕜 := 𝕜) (n := n) P)))
        (k1 k2 : Fin (n + 1)),
        Y k1 ∈ closedAttainable (compOutputs P) c →
        Y k2 ∈ closedAttainable (compOutputs P) c → k1 = k2) := by
  intro P r
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_pos : 0 < t := by linarith
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hn_pos _
  -- Define Y k = diag (-r, ..., -r [k times], +r, ..., +r [n - k times])
  let lam : Fin (n + 1) → Fin n → ℝ := fun k i => if i.1 < k.1 then -r else r
  have hlam_mono : ∀ k : Fin (n + 1), Monotone (lam k) := by
    intro k i j hij
    dsimp only [lam]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · linarith
    · omega
    · exact le_rfl
  let Y : Fin (n + 1) → HermitianMat 𝕜 n := fun k => HermitianMat.diag (lam k)
  -- Check schattenNorm t (Y k) = 1
  have hschatten : ∀ k : Fin (n + 1), schattenNorm t (Y k) = 1 := by
    intro k
    unfold schattenNorm
    rw [show HermitianMat.sortedEig (Y k) = lam k from HermitianMat.sortedEig_diag (hlam_mono k)]
    have habs : ∀ i : Fin n, |lam k i| = r := by
      intro i; dsimp only [lam]; split_ifs <;> simp [abs_of_pos hr_pos]
    simp_rw [habs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hr_pow : r ^ t = (n : ℝ)⁻¹ := by
      dsimp only [r]
      rw [← Real.rpow_mul (le_of_lt hn_pos), neg_mul, one_div_mul_cancel (ne_of_gt ht_pos),
        Real.rpow_neg_one]
    rw [hr_pow, mul_inv_cancel₀ (ne_of_gt hn_pos), Real.one_rpow]
  -- Check that P = OddPosLeadPoly.cubicPoly a has tau = 2 and its 3 branch closedRanges are (-∞, b], [-b, b], [-b, ∞)!
  -- Use OddPosLeadPoly.cubicPoly_pos_tau and the fact that -r < -b and b < r!
  have hb_pos : 0 < 2 * a ^ 3 := by positivity
  have htau2 : P.tau = 2 := OddPosLeadPoly.cubicPoly_pos_tau ha
  -- Using exists_ordered_minCover_Icc on [-r, r] with δ = 0:
  -- Actually, even more directly: -r < -b and b < r, and P.closedRange has NO branch containing both -r and r!
  have hno_both : ∀ m : Fin (P.numExtr + 1),
      ¬ (-r ∈ (P.closedRange m).toSet ∧ r ∈ (P.closedRange m).toSet) := by
    intro m ⟨h1, h2⟩
    -- If a single branch m covers both -r and r, then it covers [-r, r].
    -- Wait: the extrema of OddPosLeadPoly.cubicPoly a are -a and a, with values 2a^3 and -2a^3!
    -- For ANY branch m of OddPosLeadPoly.cubicPoly a, either hi ≤ 2a^3 < r or lo ≥ -2a^3 > -r!
    have hP_extr : P.numExtr = 2 := by
      -- Since P.tau = 2 and P.tau ≤ P.numExtr / 2 + 1 and P.p.natDegree = 3, numExtr ≤ 2 and numExtr is even and ≥ 2!
      have hdeg : P.p.natDegree = 3 := by
        dsimp [P, OddPosLeadPoly.cubicPoly]
        compute_degree!
      have hle : P.numExtr ≤ 2 := by
        have := P.card_extrFinset_le; unfold OddPosLeadPoly.numExtr; omega
      have hev := P.even_numExtr

      rcases hev with ⟨c, hc⟩
      have hc1 : c = 0 ∨ c = 1 := by omega
      rcases hc1 with rfl | rfl
      · exfalso
        have hnum0 : P.numExtr = 0 := by omega
        -- When numExtr = 0, there is only 1 branch Fin 1, so P.tau ≤ 1, contradicting P.tau = 2!
        have hcov1 : IsIntervalCover P.closedRange Set.univ ({⟨0, Nat.zero_lt_succ _⟩} : Finset (Fin (P.numExtr + 1))) := by
          intro x hx
          obtain ⟨j, _, hj⟩ := Set.mem_iUnion₂.mp (P.closedRange_covers_univ hx)
          exact Set.mem_iUnion₂.mpr ⟨⟨0, Nat.zero_lt_succ _⟩, Finset.mem_singleton_self _, by
            rwa [show j = ⟨0, Nat.zero_lt_succ _⟩ from Fin.ext (by have := j.2; omega)] at hj⟩
        have hle1 : P.tau ≤ 1 := minCoverCount_le_of_cover P.closedRange Set.univ hcov1
        omega
      · omega
    -- Now check the 3 branches m = 0, 1, 2:
    -- Since P.p = X^3 - 3a^2 X, its derivative is 3(X^2 - a^2) = 3(X - a)(X + a),
    -- so its 2 extrema are -a and +a!
    have hextr_mem : ∀ x : ℝ, IsLocalExtr P.p.eval x → x = -a ∨ x = a := by
      intro x hx
      have hd0 : deriv P.p.eval x = 0 := hx.deriv_eq_zero
      have hderiv : deriv P.p.eval x = 3 * x ^ 2 - 3 * a ^ 2 := by
        rw [(P.p.hasDerivAt x).deriv]
        simp [P, OddPosLeadPoly.cubicPoly, Polynomial.derivative_sub, Polynomial.derivative_pow,
          Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X]
      rw [hderiv] at hd0
      have hsq : x ^ 2 = a ^ 2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
    have h0_eq : P.extrPt ⟨0, by omega⟩ = -a := by
      have hlt : P.extrPt ⟨0, by omega⟩ < P.extrPt ⟨1, by omega⟩ := P.extrPt_strictMono (Fin.mk_lt_mk.mpr zero_lt_one)
      rcases hextr_mem _ (P.extrPt_mem ⟨0, by omega⟩) with h0 | h0 <;>
        rcases hextr_mem _ (P.extrPt_mem ⟨1, by omega⟩) with h1 | h1 <;> linarith
    have h1_eq : P.extrPt ⟨1, by omega⟩ = a := by
      have hlt : P.extrPt ⟨0, by omega⟩ < P.extrPt ⟨1, by omega⟩ := P.extrPt_strictMono (Fin.mk_lt_mk.mpr zero_lt_one)
      rcases hextr_mem _ (P.extrPt_mem ⟨0, by omega⟩) with h0 | h0 <;>
        rcases hextr_mem _ (P.extrPt_mem ⟨1, by omega⟩) with h1 | h1 <;> linarith
    have heval_neg : P.p.eval (-a) = 2 * a ^ 3 := by simp [P, OddPosLeadPoly.cubicPoly]; ring
    have heval_pos : P.p.eval a = -(2 * a ^ 3) := by simp [P, OddPosLeadPoly.cubicPoly]; ring
    unfold OddPosLeadPoly.closedRange ClosedInterval.toSet at h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    split_ifs at h1 h2 with hm0 hnum0 hmlt
    · have hle := h2.2
      dsimp only at hle
      rw [h0_eq, heval_neg, EReal.coe_le_coe_iff] at hle
      linarith
    · omega
    · have hle := h2.2
      dsimp only at hle
      have hi0 : (⟨m.1 - 1, by omega⟩ : Fin P.numExtr) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      have hi1 : (⟨m.1, hmlt⟩ : Fin P.numExtr) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi0, hi1, h0_eq, h1_eq, heval_neg, heval_pos] at hle
      have hmax : max ((2 * a ^ 3 : ℝ) : EReal) ((-(2 * a ^ 3) : ℝ) : EReal) = ((2 * a ^ 3 : ℝ) : EReal) :=
        max_eq_left (EReal.coe_le_coe_iff.mpr (by linarith))
      rw [hmax, EReal.coe_le_coe_iff] at hle
      linarith
    · have hge := h1.1
      dsimp only at hge
      have hi1 : (⟨P.numExtr - 1, by omega⟩ : Fin P.numExtr) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi1, h1_eq, heval_pos, EReal.coe_le_coe_iff] at hge
      linarith
  -- Now prove the 3 claims!
  refine ⟨Y, hschatten, ?_, ?_⟩
  · -- Each Y k lies in some closedAttainable (compOutputs P) c!
    intro k
    have htau_ball : tauBall P r 0 le_rfl = 2 := by
      -- Since no single branch covers both -r and r, tauBall P r 0 le_rfl ≥ 2; and P.tau = 2 gives ≤ 2!
      apply le_antisymm
      · obtain ⟨S, hScard, hScov⟩ := exists_minCover P.closedRange Set.univ P.closedRange_covers_univ
        have hScov' : IsIntervalCover (enlargedRanges P 0 le_rfl) (Set.Icc (-r) r) S := fun y _ => by
          obtain ⟨m, hmS, hmy⟩ := Set.mem_iUnion₂.mp (hScov (Set.mem_univ y))
          exact Set.mem_iUnion₂.mpr ⟨m, hmS, (P.closedRange m).subset_enlarge le_rfl hmy⟩
        have hle : tauBall P r 0 le_rfl ≤ S.card :=
          minCoverCount_le_of_cover (enlargedRanges P 0 le_rfl) (Set.Icc (-r) r) hScov'
        rw [hScard] at hle; exact hle.trans (le_of_eq htau2)
      · by_contra hlt; push Not at hlt
        have hpos : 0 < tauBall P r 0 le_rfl := tauBall_pos P hr_pos le_rfl
        have h1 : tauBall P r 0 le_rfl = 1 := by omega
        obtain ⟨S, hScard, hScov⟩ := exists_minCover (enlargedRanges P 0 le_rfl) (Set.Icc (-r) r)
          ((Set.subset_univ _).trans (enlargedRanges_cover_univ P le_rfl))
        rw [show minCoverCount (enlargedRanges P 0 le_rfl) (Set.Icc (-r) r) = 1 from h1] at hScard
        obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hScard
        obtain ⟨m1, hm1, hr1⟩ := Set.mem_iUnion₂.mp (hScov ⟨le_rfl, by linarith⟩)
        obtain ⟨m2, hm2, hr2⟩ := Set.mem_iUnion₂.mp (hScov ⟨by linarith, le_rfl⟩)
        rw [Finset.mem_singleton] at hm1 hm2
        rw [hm1] at hr1; rw [hm2] at hr2
        have h0_eq : (enlargedRanges P 0 le_rfl m).toSet = (P.closedRange m).toSet := by
          ext x
          exact ((P.closedRange m).mem_enlarge_iff le_rfl).trans (by
            simp only [ClosedInterval.toSet, Set.mem_ofPred_eq, add_zero, sub_zero])
        rw [h0_eq] at hr1 hr2
        exact hno_both m ⟨hr1, hr2⟩
    obtain ⟨e, he_cov, hlo, hhi, henllo, henhi, _, _, hfeas⟩ :=
      exists_ordered_minCover_Icc (n := n) P (by linarith : -r ≤ r) le_rfl
    have hm_ex : ∀ i : Fin n, ∃ a : Fin (tauBall P r 0 le_rfl),
        lam k i ∈ (enlargedRanges P 0 le_rfl (e a)).toSet := fun i =>
      he_cov (lam k i) (by dsimp [lam]; split_ifs <;> constructor <;> linarith)
    choose v hv using hm_ex
    obtain ⟨m, hm_mem⟩ := mem_sorted_word_of_monotone_intervals
      (fun a => enlargedRanges P 0 le_rfl (e a)) henllo.monotone henhi.monotone
      (hlam_mono k) hv
    obtain ⟨c, hc⟩ := (componentWord_bijective (𝕜 := 𝕜) (n := n) P).2 ⟨fun i => e (m.1 i), hfeas m⟩
    refine ⟨c, ?_⟩
    change Y k ∈ closure (matPoly P '' componentSet (matPoly P) c)
    rw [closedOutput_component_eq P c]
    intro i
    rw [show HermitianMat.sortedEig (Y k) = lam k from HermitianMat.sortedEig_diag (hlam_mono k)]
    rw [show componentWord P c = fun j => e (m.1 j) from congrArg Subtype.val hc]
    have hmem := hm_mem i
    have h0_eq : (enlargedRanges P 0 le_rfl (e (m.1 i))).toSet = (P.closedRange (e (m.1 i))).toSet := by
      ext x; unfold enlargedRanges ClosedInterval.enlarge ClosedInterval.toSet
      simp only [Set.mem_ofPred_eq, neg_zero, EReal.coe_zero, add_zero]
    rw [h0_eq] at hmem; exact hmem
  · -- Uniqueness: no single component c contains both Y k1 and Y k2 for k1 ≠ k2!
    intro c k1 k2 hk1 hk2
    change Y k1 ∈ closure (matPoly P '' componentSet (matPoly P) c) at hk1
    change Y k2 ∈ closure (matPoly P '' componentSet (matPoly P) c) at hk2
    rw [closedOutput_component_eq P c] at hk1 hk2
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · let i : Fin n := ⟨k1.1, by have := k2.2; omega⟩
      have h1 := hk1 i
      have h2 := hk2 i
      rw [show HermitianMat.sortedEig (Y k1) = lam k1 from HermitianMat.sortedEig_diag (hlam_mono k1)] at h1
      rw [show HermitianMat.sortedEig (Y k2) = lam k2 from HermitianMat.sortedEig_diag (hlam_mono k2)] at h2
      dsimp only [lam, i] at h1 h2
      rw [ite_eq_right (lt_irrefl k1.1)] at h1
      rw [ite_eq_left hlt] at h2
      exact hno_both (componentWord P c i) ⟨h2, h1⟩
    · let i : Fin n := ⟨k2.1, by have := k1.2; omega⟩
      have h1 := hk1 i
      have h2 := hk2 i
      rw [show HermitianMat.sortedEig (Y k1) = lam k1 from HermitianMat.sortedEig_diag (hlam_mono k1)] at h1
      rw [show HermitianMat.sortedEig (Y k2) = lam k2 from HermitianMat.sortedEig_diag (hlam_mono k2)] at h2
      dsimp only [lam, i] at h1 h2
      rw [ite_eq_left hgt] at h1
      rw [ite_eq_right (lt_irrefl k2.1)] at h2
      exact hno_both (componentWord P c i) ⟨h1, h2⟩

end StructureCompetition.MatrixPolynomial
