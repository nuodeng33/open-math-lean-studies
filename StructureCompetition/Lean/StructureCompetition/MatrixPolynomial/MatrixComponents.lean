module

public import StructureCompetition.MatrixPolynomial.MatrixOpenLocus
public import StructureCompetition.Components

/-!
# Connected Components and Closed Output Sets of Matrix Polynomials (§1 Lemma 2)

Formalizes Lemma 2 of MATRIX-POLYNOMIAL.md:
- Unitary invariance of sorted eigenvalues: sortedEig_conj.
- Path-connectedness of unitary conjugation orbits of diagonal Hermitian matrices
  via explicit 2x2 Givens rotations (working uniformly for both R and C via RCLike).
- Output words outputWord P A : Fin n → Fin (P.numExtr + 1) and feasible words IsFeasibleWord P w.
- Local constancy of outputWord P on robustLocus (matPoly P).
- Path-connectedness of each feasible word fiber { A ∈ robustLocus (matPoly P) | outputWord P A = w }.
- Exact bijection between ConnectedComponents (robustLocus (matPoly P)) and feasible output words.
- Exact closed-output formula Eq. (2):
  closure (matPoly P '' componentSet (matPoly P) c) =
    { Y | ∀ i, sortedEig Y i ∈ (P.closedRange (w i)).toSet }.
-/

@[expose] public section

namespace StructureCompetition.MatrixPolynomial

open Matrix Polynomial Set Filter Topology Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace unitInterval

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-! ### Unitary Invariance of Sorted Eigenvalues -/

/-- Unitary conjugation preserves the sorted eigenvalue vector sortedEig. -/
lemma sortedEig_conj (U : Matrix.unitaryGroup (Fin n) 𝕜) (A : HermitianMat 𝕜 n) :
    HermitianMat.sortedEig (HermitianMat.conj U A) = HermitianMat.sortedEig A := by
  funext i
  let B : HermitianMat 𝕜 n := HermitianMat.conj U A
  let E := EuclideanSpace 𝕜 (Fin n)
  let Ulin : E →ₗ[𝕜] E := U.1.toEuclideanLin
  let Ustar : E →ₗ[𝕜] E := U.1ᴴ.toEuclideanLin
  have hUstarU : ∀ x : E, Ustar (Ulin x) = x := by
    intro x
    have hmul : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
    have hact : Ustar (Ulin x) = (U.1ᴴ * U.1).toEuclideanLin x := by
      ext j; simp [Ustar, Ulin, E, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hact, hmul]; simp
  have hUUstar : ∀ x : E, Ulin (Ustar x) = x := by
    intro x
    have hmul : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
    have hact : Ulin (Ustar x) = (U.1 * U.1ᴴ).toEuclideanLin x := by
      ext j; simp [Ustar, Ulin, E, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hact, hmul]; simp
  have hinner_U : ∀ x y : E, ⟪Ulin x, y⟫_𝕜 = ⟪x, Ustar y⟫_𝕜 := by
    intro x y
    dsimp only [Ulin, Ustar]
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  have hre_B : ∀ x : E, RCLike.re ⟪x, B.1.toEuclideanLin x⟫_𝕜 =
      RCLike.re ⟪Ustar x, A.1.toEuclideanLin (Ustar x)⟫_𝕜 := by
    intro x
    have hBx : B.1.toEuclideanLin x = Ulin (A.1.toEuclideanLin (Ustar x)) := by
      ext j; simp [B, HermitianMat.conj, Ulin, Ustar, E, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hBx]
    have h1 : ⟪x, Ulin (A.1.toEuclideanLin (Ustar x))⟫_𝕜 =
        ⟪Ustar x, A.1.toEuclideanLin (Ustar x)⟫_𝕜 := by
      calc ⟪x, Ulin (A.1.toEuclideanLin (Ustar x))⟫_𝕜
          = ⟪Ulin (Ustar x), Ulin (A.1.toEuclideanLin (Ustar x))⟫_𝕜 := by rw [hUUstar]
        _ = ⟪Ustar x, Ustar (Ulin (A.1.toEuclideanLin (Ustar x)))⟫_𝕜 := hinner_U _ _
        _ = ⟪Ustar x, A.1.toEuclideanLin (Ustar x)⟫_𝕜 := by rw [hUstarU]
    rw [h1]
  have hnorm_Ustar : ∀ x : E, ‖Ustar x‖ = ‖x‖ := by
    intro x
    have hsq : ‖Ustar x‖ ^ 2 = ‖x‖ ^ 2 := by
      have h1 : (‖Ustar x‖ ^ 2 : ℝ) = RCLike.re ⟪Ustar x, Ustar x⟫_𝕜 := by
        rw [inner_self_eq_norm_sq_to_K]; simp
      have h2 : (‖x‖ ^ 2 : ℝ) = RCLike.re ⟪x, x⟫_𝕜 := by
        rw [inner_self_eq_norm_sq_to_K]; simp
      rw [h1, h2]
      have h3 : ⟪x, x⟫_𝕜 = ⟪Ustar x, Ustar x⟫_𝕜 := by
        calc ⟪x, x⟫_𝕜 = ⟪Ulin (Ustar x), x⟫_𝕜 := by rw [hUUstar]
          _ = ⟪Ustar x, Ustar x⟫_𝕜 := hinner_U _ _
      rw [h3]
    nlinarith [norm_nonneg (Ustar x), norm_nonneg x]
  let bA := HermitianMat.sortedBasis A
  let bB := HermitianMat.sortedBasis B
  -- Helper: show sortedEig B i ≤ sortedEig A i via subspace intersection!
  have hle : ∀ (X Y : HermitianMat 𝕜 n) (T : E →ₗ[𝕜] E),
      (∀ x, RCLike.re ⟪x, X.1.toEuclideanLin x⟫_𝕜 = RCLike.re ⟪T x, Y.1.toEuclideanLin (T x)⟫_𝕜) →
      (∀ x, ‖T x‖ = ‖x‖) →
      HermitianMat.sortedEig X i ≤ HermitianMat.sortedEig Y i := by
    intro X Y T hreT hnormT
    let bX := HermitianMat.sortedBasis X
    let bY := HermitianMat.sortedBasis Y
    let S : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range (fun k : { k : Fin n // i ≤ k } => bX k.1))
    let K : Submodule 𝕜 E := LinearMap.ker (LinearMap.pi fun k : { k : Fin n // i < k } =>
      (innerSL 𝕜 (bY k.1)).toLinearMap.comp T)
    have hdimE : Module.finrank 𝕜 E = n := by simp [E]
    have hdimS : Module.finrank 𝕜 S = n - i.1 := by
      have hind : LinearIndependent 𝕜 (fun k : { k : Fin n // i ≤ k } => bX k.1) :=
        bX.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
      rw [finrank_span_eq_card hind]
      have hcard : Fintype.card { k : Fin n // i ≤ k } = (Finset.univ.filter fun k : Fin n => i ≤ k).card :=
        Fintype.card_subtype _
      rw [hcard]
      have hfilt : (Finset.univ.filter fun k : Fin n => i ≤ k).card = n - i.1 := by
        have hbij : (Finset.univ.filter fun k : Fin n => i ≤ k).card = (Finset.Ico i.1 n).card := by
          refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            exact Finset.mem_Ico.mpr ⟨hk, k.2⟩
          · intro a _ b _ h; exact Fin.ext h
          · intro m hm; rw [Finset.mem_Ico] at hm
            exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
        rw [hbij, Nat.card_Ico]
      exact hfilt
    have hdimK : i.1 + 1 ≤ Module.finrank 𝕜 K := by
      have hrank := LinearMap.finrank_range_add_finrank_ker
        (LinearMap.pi fun k : { k : Fin n // i < k } => (innerSL 𝕜 (bY k.1)).toLinearMap.comp T)
      have hrange_le : Module.finrank 𝕜 (LinearMap.range (LinearMap.pi fun k : { k : Fin n // i < k } =>
          (innerSL 𝕜 (bY k.1)).toLinearMap.comp T)) ≤ Fintype.card { k : Fin n // i < k } := by
        calc Module.finrank 𝕜 _ ≤ Module.finrank 𝕜 ({ k : Fin n // i < k } → 𝕜) := Submodule.finrank_le _
          _ = Fintype.card { k : Fin n // i < k } := by simp
      have hcard : Fintype.card { k : Fin n // i < k } = n - (i.1 + 1) := by
        rw [Fintype.card_subtype]
        have hbij : (Finset.univ.filter fun k : Fin n => i < k).card = (Finset.Ico (i.1 + 1) n).card := by
          refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            exact Finset.mem_Ico.mpr ⟨hk, k.2⟩
          · intro a _ b _ h; exact Fin.ext h
          · intro m hm; rw [Finset.mem_Ico] at hm
            exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
        rw [hbij, Nat.card_Ico]
      rw [hcard] at hrange_le
      rw [hdimE] at hrank
      change Module.finrank 𝕜 _ + Module.finrank 𝕜 K = n at hrank
      have hi_lt : i.1 < n := i.2
      omega
    have hne_bot : (S ⊓ K : Submodule 𝕜 E) ≠ ⊥ := by
      intro hbot
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq S K
      have hbot_dim : Module.finrank 𝕜 ↥(S ⊓ K) = 0 := by rw [hbot]; exact finrank_bot 𝕜 E
      rw [hbot_dim, add_zero] at hsum
      have hsup_le : Module.finrank 𝕜 ↥(S ⊔ K) ≤ n :=
        (Submodule.finrank_le _).trans_eq hdimE
      omega
    obtain ⟨x, hxSK, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hxS : x ∈ S := hxSK.1
    have hxK : x ∈ K := hxSK.2
    have hnorm_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
    -- Lower bound: sortedEig X i * ‖x‖^2 ≤ re ⟪x, X x⟫
    have hlow : HermitianMat.sortedEig X i * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, X.1.toEuclideanLin x⟫_𝕜 := by
      rw [HermitianMat.re_inner_eq_sum_sortedEig X x]
      have hnorm_eq : ‖x‖ ^ 2 = ∑ k : Fin n, ‖⟪bX k, x⟫_𝕜‖ ^ 2 :=
        (bX.sum_sq_norm_inner_right x).symm
      rw [hnorm_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hik : i ≤ k
      · exact mul_le_mul_of_nonneg_right (HermitianMat.sortedEig_monotone X hik) (sq_nonneg _)
      · have hzero : ⟪bX k, x⟫_𝕜 = 0 := by
          have horth : ∀ y ∈ S, ⟪bX k, y⟫_𝕜 = 0 := by
            intro y hy
            refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 => by rw [inner_add_right, h1, h2, add_zero])
              (fun c _ _ h => by rw [inner_smul_right, h, mul_zero]) hy
            rintro _ ⟨⟨m, hm⟩, rfl⟩
            exact bX.orthonormal.2 (fun heq => by subst heq; exact hik hm)
          exact horth x hxS
        simp [bX, hzero]
    -- Upper bound: re ⟪T x, Y (T x)⟫ ≤ sortedEig Y i * ‖T x‖^2
    have hhigh : RCLike.re ⟪T x, Y.1.toEuclideanLin (T x)⟫_𝕜 ≤ HermitianMat.sortedEig Y i * ‖T x‖ ^ 2 := by
      rw [HermitianMat.re_inner_eq_sum_sortedEig Y (T x)]
      have hnorm_eq : ‖T x‖ ^ 2 = ∑ k : Fin n, ‖⟪bY k, T x⟫_𝕜‖ ^ 2 :=
        (bY.sum_sq_norm_inner_right (T x)).symm
      rw [hnorm_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hki : k ≤ i
      · exact mul_le_mul_of_nonneg_right (HermitianMat.sortedEig_monotone Y hki) (sq_nonneg _)
      · have hik : i < k := lt_of_not_ge hki
        have hzero : ⟪bY k, T x⟫_𝕜 = 0 := by
          have hmem := LinearMap.mem_ker.mp hxK
          exact congrFun hmem ⟨k, hik⟩
        simp [bY, hzero]
    rw [hreT x] at hlow; rw [hnormT x] at hhigh
    nlinarith
  have h1 : HermitianMat.sortedEig B i ≤ HermitianMat.sortedEig A i := hle B A Ustar hre_B hnorm_Ustar
  have hre_A : ∀ x : E, RCLike.re ⟪x, A.1.toEuclideanLin x⟫_𝕜 =
      RCLike.re ⟪Ulin x, B.1.toEuclideanLin (Ulin x)⟫_𝕜 := by
    intro x; rw [hre_B (Ulin x), hUstarU]
  have hnorm_Ulin : ∀ x : E, ‖Ulin x‖ = ‖x‖ := by
    intro x; rw [← hnorm_Ustar (Ulin x), hUstarU]
  have h2 : HermitianMat.sortedEig A i ≤ HermitianMat.sortedEig B i := hle A B Ulin hre_A hnorm_Ulin
  exact le_antisymm h1 h2

/-! ### Unitary Orbit Path-Connectedness via Givens Rotations -/

/-- 2x2 Givens unitary matrix acting on coordinates (p, q) with phase α (star α * α = 1) and angle φ. -/
noncomputable def givensMat (p q : Fin n) (α : 𝕜) (φ : ℝ) : Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.of fun i j =>
    if i = p ∧ j = p then (Real.cos φ : 𝕜)
    else if i = p ∧ j = q then (Real.sin φ : 𝕜) * star α
    else if i = q ∧ j = p then -((Real.sin φ : 𝕜) * α)
    else if i = q ∧ j = q then (Real.cos φ : 𝕜)
    else if i = j then 1 else 0

lemma givensMat_zero (p q : Fin n) (hpq : p ≠ q) (α : 𝕜) :
    givensMat p q α 0 = 1 := by
  ext i j
  simp only [givensMat, Matrix.of_apply, Real.cos_zero, Real.sin_zero,
    RCLike.ofReal_one, RCLike.ofReal_zero, zero_mul, neg_zero, Matrix.one_apply]
  by_cases hip : i = p <;> by_cases hjp : j = p <;>
    by_cases hiq : i = q <;> by_cases hjq : j = q <;>
    simp_all

lemma givensMat_mem_unitaryGroup (p q : Fin n) (hpq : p ≠ q) {α : 𝕜}
    (hα : star α * α = 1) (φ : ℝ) :
    givensMat p q α φ ∈ Matrix.unitaryGroup (Fin n) 𝕜 := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hα' : α * star α = 1 := by rw [mul_comm]; exact hα
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply]
  have htrig : ((Real.cos φ : 𝕜) * (Real.cos φ : 𝕜)) + ((Real.sin φ : 𝕜) * (Real.sin φ : 𝕜)) = 1 := by
    rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul, ← RCLike.ofReal_add, ← sq, ← sq,
      Real.cos_sq_add_sin_sq, RCLike.ofReal_one]
  by_cases hip : i = p
  · subst hip
    have hsum : ∑ k : Fin n, star (givensMat i q α φ k i) * givensMat i q α φ k j =
        star (givensMat i q α φ i i) * givensMat i q α φ i j +
        star (givensMat i q α φ q i) * givensMat i q α φ q j := by
      rw [← Finset.sum_subset (s₁ := {i, q}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hpq]
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [givensMat, hk.1, hk.2]
    rw [hsum]
    by_cases hji : j = i
    · subst hji
      simp only [givensMat, Matrix.of_apply, true_and, hpq.symm, false_and, ↓reduceIte,
        star_neg, star_mul, RCLike.star_def, RCLike.conj_ofReal]
      calc (Real.cos φ : 𝕜) * (Real.cos φ : 𝕜) +
            -(star α * (Real.sin φ : 𝕜)) * -((Real.sin φ : 𝕜) * α)
          = (Real.cos φ : 𝕜) * (Real.cos φ : 𝕜) + ((Real.sin φ : 𝕜) * (Real.sin φ : 𝕜)) * (star α * α) := by ring
        _ = 1 := by rw [hα, mul_one, htrig]
    · by_cases hjq : j = q
      · subst hjq
        simp only [givensMat, Matrix.of_apply, true_and, hpq, hpq.symm, false_and, ↓reduceIte,
          star_neg, star_mul, RCLike.star_def, RCLike.conj_ofReal]
        ring
      · simp [givensMat, hji, hjq, hpq, hpq.symm, Ne.symm hji, Ne.symm hjq]
  · by_cases hiq : i = q
    · subst hiq
      have hsum : ∑ k : Fin n, star (givensMat p i α φ k i) * givensMat p i α φ k j =
          star (givensMat p i α φ p i) * givensMat p i α φ p j +
          star (givensMat p i α φ i i) * givensMat p i α φ i j := by
        rw [← Finset.sum_subset (s₁ := {p, i}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hpq]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [givensMat, hk.1, hk.2]
      rw [hsum]
      by_cases hjp : j = p
      · subst hjp
        simp only [givensMat, Matrix.of_apply, true_and, hpq, hpq.symm, false_and, ↓reduceIte,
          star_mul, RCLike.star_def, RCLike.conj_ofReal, RCLike.conj_conj]
        ring
      · by_cases hji : j = i
        · subst hji
          simp only [givensMat, Matrix.of_apply, true_and, hpq.symm, false_and, ↓reduceIte,
            star_mul, RCLike.star_def, RCLike.conj_ofReal, RCLike.conj_conj]
          calc α * (Real.sin φ : 𝕜) * ((Real.sin φ : 𝕜) * (starRingEnd 𝕜) α) + (Real.cos φ : 𝕜) * (Real.cos φ : 𝕜)
              = (Real.cos φ : 𝕜) * (Real.cos φ : 𝕜) + ((Real.sin φ : 𝕜) * (Real.sin φ : 𝕜)) * (α * star α) := by
                  rw [RCLike.star_def]; ring
            _ = 1 := by rw [hα', mul_one, htrig]
        · simp [givensMat, hjp, hji, hpq, hpq.symm, Ne.symm hji, Ne.symm hjp]
    · have hsum : ∑ k : Fin n, star (givensMat p q α φ k i) * givensMat p q α φ k j =
          star (givensMat p q α φ i i) * givensMat p q α φ i j := by
        rw [Finset.sum_eq_single i]
        · intro k _ hki
          simp [givensMat, hip, hiq, hki]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hsum]
      by_cases hij : i = j
      · subst hij; simp [givensMat, hip, hiq]
      · simp [givensMat, hip, hiq, hij]

lemma continuous_givensMat (p q : Fin n) (α : 𝕜) :
    Continuous (fun φ : ℝ => givensMat p q α φ) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  dsimp only [givensMat, Matrix.of_apply]
  split_ifs
  · exact RCLike.continuous_ofReal.comp Real.continuous_cos
  · exact (RCLike.continuous_ofReal.comp Real.continuous_sin).mul continuous_const
  · exact ((RCLike.continuous_ofReal.comp Real.continuous_sin).mul continuous_const).neg
  · exact RCLike.continuous_ofReal.comp Real.continuous_cos
  · exact continuous_const
  · exact continuous_const

lemma givensMat_mul_apply_ne (p q : Fin n) (α : 𝕜) (φ : ℝ)
    (M : Matrix (Fin n) (Fin n) 𝕜) {i j : Fin n} (hip : i ≠ p) (hiq : i ≠ q) :
    (givensMat p q α φ * M) i j = M i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [givensMat, hip, hiq]
  · intro k _ hki; simp [givensMat, hip, hiq, Ne.symm hki]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma givensMat_mul_apply_q (p q : Fin n) (hpq : p ≠ q) (α : 𝕜) (φ : ℝ)
    (M : Matrix (Fin n) (Fin n) 𝕜) (j : Fin n) :
    (givensMat p q α φ * M) q j =
      -((Real.sin φ : 𝕜) * α) * M p j + (Real.cos φ : 𝕜) * M q j := by
  rw [Matrix.mul_apply, ← Finset.sum_subset (s₁ := {p, q}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair hpq]
    simp [givensMat, hpq, hpq.symm]
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [givensMat, hk.1, hk.2, Ne.symm hk.2]

lemma givensMat_mul_apply_p (p q : Fin n) (hpq : p ≠ q) (α : 𝕜) (φ : ℝ)
    (M : Matrix (Fin n) (Fin n) 𝕜) (j : Fin n) :
    (givensMat p q α φ * M) p j =
      (Real.cos φ : 𝕜) * M p j + (Real.sin φ : 𝕜) * star α * M q j := by
  rw [Matrix.mul_apply, ← Finset.sum_subset (s₁ := {p, q}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair hpq]
    simp [givensMat, hpq.symm]
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [givensMat, hk.1, hk.2, Ne.symm hk.1]

lemma exists_givens_zero_entry (U : Matrix.unitaryGroup (Fin n) 𝕜) (p q : Fin n) (hpq : p ≠ q) :
    ∃ V : Matrix.unitaryGroup (Fin n) 𝕜,
      Joined U V ∧
      V.1 q p = 0 ∧
      (∀ i j, i ≠ p → i ≠ q → V.1 i j = U.1 i j) ∧
      (∀ j, U.1 p j = 0 → U.1 q j = 0 → V.1 p j = 0 ∧ V.1 q j = 0) := by
  let a := U.1 p p
  let b := U.1 q p
  by_cases hb : b = 0
  · exact ⟨U, Joined.refl U, hb, fun _ _ _ _ => rfl, fun _ h1 h2 => ⟨h1, h2⟩⟩
  · have hbnorm : 0 < ‖b‖ := norm_pos_iff.mpr hb
    let r : ℝ := Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr_sq : r ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := Real.sq_sqrt (by positivity)
    let u_a : 𝕜 := if a = 0 then 1 else ((‖a‖⁻¹ : ℝ) : 𝕜) * a
    let u_b : 𝕜 := ((‖b‖⁻¹ : ℝ) : 𝕜) * b
    have hstar_mul : ∀ z : 𝕜, star z * z = ((‖z‖ ^ 2 : ℝ) : 𝕜) := by
      intro z
      rw [mul_comm, RCLike.star_def, RCLike.mul_conj]; push_cast; rfl
    have hua_unit : star u_a * u_a = 1 := by
      by_cases ha : a = 0
      · simp [u_a, ha]
      · have han : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
        simp only [u_a, ite_eq_right ha, star_mul, RCLike.star_def, RCLike.conj_ofReal]
        calc (starRingEnd 𝕜) a * ((‖a‖⁻¹ : ℝ) : 𝕜) * (((‖a‖⁻¹ : ℝ) : 𝕜) * a)
            = (((‖a‖⁻¹ * ‖a‖⁻¹ : ℝ) : 𝕜)) * (star a * a) := by
                rw [RCLike.ofReal_mul, RCLike.star_def]; ring
          _ = (((‖a‖⁻¹ * ‖a‖⁻¹ : ℝ) : 𝕜)) * ((‖a‖ ^ 2 : ℝ) : 𝕜) := by rw [hstar_mul]
          _ = 1 := by
              rw [← RCLike.ofReal_mul, sq, show ‖a‖⁻¹ * ‖a‖⁻¹ * (‖a‖ * ‖a‖) = 1 by field_simp,
                RCLike.ofReal_one]
    have hub_unit : star u_b * u_b = 1 := by
      have hbn : ‖b‖ ≠ 0 := ne_of_gt hbnorm
      simp only [u_b, star_mul, RCLike.star_def, RCLike.conj_ofReal]
      calc (starRingEnd 𝕜) b * ((‖b‖⁻¹ : ℝ) : 𝕜) * (((‖b‖⁻¹ : ℝ) : 𝕜) * b)
          = (((‖b‖⁻¹ * ‖b‖⁻¹ : ℝ) : 𝕜)) * (star b * b) := by
              rw [RCLike.ofReal_mul, RCLike.star_def]; ring
        _ = (((‖b‖⁻¹ * ‖b‖⁻¹ : ℝ) : 𝕜)) * ((‖b‖ ^ 2 : ℝ) : 𝕜) := by rw [hstar_mul]
        _ = 1 := by
            rw [← RCLike.ofReal_mul, sq, show ‖b‖⁻¹ * ‖b‖⁻¹ * (‖b‖ * ‖b‖) = 1 by field_simp,
              RCLike.ofReal_one]
    have ha_eq : a = (‖a‖ : 𝕜) * u_a := by
      by_cases ha : a = 0
      · simp [ha]
      · have han : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
        simp only [u_a, ite_eq_right ha]
        rw [← mul_assoc, ← RCLike.ofReal_mul, mul_inv_cancel₀ han, RCLike.ofReal_one, one_mul]
    have hb_eq : b = (‖b‖ : 𝕜) * u_b := by
      have hbn : ‖b‖ ≠ 0 := ne_of_gt hbnorm
      simp only [u_b]
      rw [← mul_assoc, ← RCLike.ofReal_mul, mul_inv_cancel₀ hbn, RCLike.ofReal_one, one_mul]
    let α : 𝕜 := star u_a * u_b
    have hα : star α * α = 1 := by
      calc star α * α = (star u_b * u_a) * (star u_a * u_b) := by simp [α, star_mul]
        _ = star u_b * (u_a * star u_a) * u_b := by ring
        _ = star u_b * 1 * u_b := by rw [mul_comm u_a (star u_a), hua_unit]
        _ = 1 := by rw [mul_one, hub_unit]
    have hα_ua : α * u_a = u_b := by
      calc α * u_a = (star u_a * u_b) * u_a := rfl
        _ = (star u_a * u_a) * u_b := by ring
        _ = u_b := by rw [hua_unit, one_mul]
    let θ : ℝ := Real.arccos (‖a‖ / r)
    have hcos_le : ‖a‖ / r ≤ 1 := by
      rw [div_le_one hr_pos]
      have : ‖a‖ ^ 2 ≤ r ^ 2 := by rw [hr_sq]; linarith [sq_nonneg ‖b‖]
      nlinarith [norm_nonneg a]
    have hcos_ge : -1 ≤ ‖a‖ / r := by
      have : 0 ≤ ‖a‖ / r := div_nonneg (norm_nonneg a) (le_of_lt hr_pos)
      linarith
    have hcosθ : Real.cos θ = ‖a‖ / r := Real.cos_arccos hcos_ge hcos_le
    have hsinθ : Real.sin θ = ‖b‖ / r := by
      rw [Real.sin_arccos]
      have hsub : 1 - (‖a‖ / r) ^ 2 = (‖b‖ / r) ^ 2 := by
        have hr_ne : r ≠ 0 := ne_of_gt hr_pos
        field_simp [hr_ne]
        linarith [hr_sq]
      rw [hsub, Real.sqrt_sq (div_nonneg (le_of_lt hbnorm) (le_of_lt hr_pos))]
    let G : ℝ → Matrix.unitaryGroup (Fin n) 𝕜 := fun φ =>
      ⟨givensMat p q α φ, givensMat_mem_unitaryGroup p q hpq hα φ⟩
    let V : Matrix.unitaryGroup (Fin n) 𝕜 := G θ * U
    refine ⟨V, ?_, ?_, ?_, ?_⟩
    · refine ⟨{
        toFun := fun t => G ((t : ℝ) * θ) * U
        continuous_toFun := by
          have hG : Continuous G := (continuous_givensMat p q α).subtype_mk _
          exact (hG.comp (continuous_subtypeVal.mul continuous_const)).mul continuous_const
        source' := by
          apply Subtype.ext
          change givensMat p q α ((0 : ℝ) * θ) * U.1 = U.1
          rw [zero_mul, givensMat_zero p q hpq, Matrix.one_mul]
        target' := by
          apply Subtype.ext
          change givensMat p q α ((1 : ℝ) * θ) * U.1 = (G θ * U).1
          change givensMat p q α ((1 : ℝ) * θ) * U.1 = givensMat p q α θ * U.1; rw [one_mul]
      }⟩
    · change (givensMat p q α θ * U.1) q p = 0
      rw [givensMat_mul_apply_q p q hpq, hcosθ, hsinθ]
      change -(((‖b‖ / r : ℝ) : 𝕜) * α) * a + ((‖a‖ / r : ℝ) : 𝕜) * b = 0
      have h1 : -(((‖b‖ / r : ℝ) : 𝕜) * α) * a = -(((‖b‖ / r : ℝ) : 𝕜) * α) * ((‖a‖ : 𝕜) * u_a) :=
        congrArg _ ha_eq
      have h2 : ((‖a‖ / r : ℝ) : 𝕜) * b = ((‖a‖ / r : ℝ) : 𝕜) * ((‖b‖ : 𝕜) * u_b) :=
        congrArg _ hb_eq
      rw [h1, h2]
      calc -(((‖b‖ / r : ℝ) : 𝕜) * α) * ((‖a‖ : 𝕜) * u_a) + ((‖a‖ / r : ℝ) : 𝕜) * ((‖b‖ : 𝕜) * u_b)
          = -(((‖b‖ / r * ‖a‖ : ℝ) : 𝕜)) * (α * u_a) + (((‖a‖ / r * ‖b‖ : ℝ) : 𝕜)) * u_b := by
              rw [RCLike.ofReal_mul, RCLike.ofReal_mul]; ring
        _ = 0 := by
              rw [hα_ua, show ‖b‖ / r * ‖a‖ = ‖a‖ / r * ‖b‖ by ring]; ring
    · intro i j hip hiq
      exact givensMat_mul_apply_ne p q α θ U.1 hip hiq
    · intro j hpj hqj
      constructor
      · change (givensMat p q α θ * U.1) p j = 0
        rw [givensMat_mul_apply_p p q hpq, hpj, hqj]; simp
      · change (givensMat p q α θ * U.1) q j = 0
        rw [givensMat_mul_apply_q p q hpq, hpj, hqj]; simp

lemma isDiagonal_of_upperTriangular_unitary (V : Matrix.unitaryGroup (Fin n) 𝕜)
    (hupper : ∀ i j : Fin n, j.1 < i.1 → V.1 i j = 0) :
    ∀ i j : Fin n, i ≠ j → V.1 i j = 0 := by
  have hrow_sum : ∀ i : Fin n, ∑ j : Fin n, ‖V.1 i j‖ ^ 2 = 1 := by
    intro i
    have hmul : V.1 * V.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp V.2
    have hii := congrFun (congrFun hmul i) i
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hii
    have hcast : ((∑ j : Fin n, ‖V.1 i j‖ ^ 2 : ℝ) : 𝕜) = 1 := by
      rw [RCLike.ofReal_sum, ← hii]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [RCLike.star_def, RCLike.mul_conj]; push_cast; rfl
    exact RCLike.ofReal_injective (by rw [RCLike.ofReal_one (K := 𝕜)]; exact hcast)
  have hcol_sum : ∀ j : Fin n, ∑ i : Fin n, ‖V.1 i j‖ ^ 2 = 1 := by
    intro j
    have hmul : V.1ᴴ * V.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp V.2
    have hjj := congrFun (congrFun hmul j) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hjj
    have hcast : ((∑ i : Fin n, ‖V.1 i j‖ ^ 2 : ℝ) : 𝕜) = 1 := by
      rw [RCLike.ofReal_sum, ← hjj]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, RCLike.star_def, RCLike.mul_conj]; push_cast; rfl
    exact RCLike.ofReal_injective (by rw [RCLike.ofReal_one (K := 𝕜)]; exact hcast)
  have hstrict_upper : ∀ k : ℕ, ∀ (i : Fin n), i.1 < k → ∀ (j : Fin n), i.1 < j.1 → V.1 i j = 0 := by
    intro k
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi j hij
      by_cases hik : i.1 < k
      · exact ih i hik j hij
      · have hik_eq : i.1 = k := by omega
        have hdiag_norm : ‖V.1 i i‖ ^ 2 = 1 := by
          rw [← hcol_sum i, Finset.sum_eq_single i]
          · intro m _ hmi
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hmi) with hlt | hgt
            · rw [ih m (by omega) i hlt, norm_zero, zero_pow two_ne_zero]
            · rw [hupper m i hgt, norm_zero, zero_pow two_ne_zero]
          · intro h; exact absurd (Finset.mem_univ i) h
        have hzero : ‖V.1 i j‖ ^ 2 = 0 := by
          have hle : ‖V.1 i i‖ ^ 2 + ‖V.1 i j‖ ^ 2 ≤ ∑ m : Fin n, ‖V.1 i m‖ ^ 2 := by
            have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
            have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
            calc ‖V.1 i i‖ ^ 2 + ‖V.1 i j‖ ^ 2
                = ∑ m ∈ ({i, j} : Finset (Fin n)), ‖V.1 i m‖ ^ 2 := (Finset.sum_pair (f := fun m => ‖V.1 i m‖ ^ 2) hne).symm
              _ ≤ ∑ m : Fin n, ‖V.1 i m‖ ^ 2 :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
          rw [hrow_sum i, hdiag_norm] at hle
          nlinarith [sq_nonneg ‖V.1 i j‖]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  intro i j hij
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact hstrict_upper n i i.2 j hlt
  · exact hupper i j hgt

lemma exists_joined_diagonal_unitary (U : Matrix.unitaryGroup (Fin n) 𝕜) :
    ∃ V : Matrix.unitaryGroup (Fin n) 𝕜,
      Joined U V ∧ ∀ i j : Fin n, i ≠ j → V.1 i j = 0 := by
  have hcol_step : ∀ (p : Fin n) (m : ℕ) (U0 : Matrix.unitaryGroup (Fin n) 𝕜),
      (∀ i j : Fin n, j.1 < p.1 → j.1 < i.1 → U0.1 i j = 0) →
      ∃ V : Matrix.unitaryGroup (Fin n) 𝕜,
        Joined U0 V ∧
        (∀ i j : Fin n, j.1 < p.1 → j.1 < i.1 → V.1 i j = 0) ∧
        (∀ i : Fin n, p.1 < i.1 → i.1 < m → V.1 i p = 0) := by
    intro p m
    induction m with
    | zero =>
      intro U0 hprev
      exact ⟨U0, Joined.refl U0, hprev, fun _ _ hi => by omega⟩
    | succ m ih =>
      intro U0 hprev
      obtain ⟨U1, hJ1, hprev1, hcol1⟩ := ih U0 hprev
      by_cases hm : p.1 < m ∧ m < n
      · let q : Fin n := ⟨m, hm.2⟩
        have hpq : p ≠ q := fun h => by
          have := congrArg Fin.val h; dsimp [q] at this; omega
        obtain ⟨V, hJV, hVqp, hVother, hVzero⟩ := exists_givens_zero_entry U1 p q hpq
        refine ⟨V, hJ1.trans hJV, ?_, ?_⟩
        · intro i j hjp hji
          by_cases hip : i = p
          · subst hip; exact (hVzero j (hprev1 i j hjp hji) (hprev1 q j hjp (by dsimp [q]; omega))).1
          · by_cases hiq : i = q
            · subst hiq; exact (hVzero j (hprev1 p j hjp (by omega)) (hprev1 q j hjp hji)).2
            · rw [hVother i j hip hiq]; exact hprev1 i j hjp hji
        · intro i hpi him
          by_cases him_eq : i.1 = m
          · have hiq : i = q := Fin.ext him_eq
            rw [hiq]; exact hVqp
          · have hiq : i ≠ q := fun h => him_eq (congrArg Fin.val h)
            have hip : i ≠ p := fun h => by
              have := congrArg Fin.val h; omega
            rw [hVother i p hip hiq]
            exact hcol1 i hpi (by omega)
      · refine ⟨U1, hJ1, hprev1, fun i hpi him => ?_⟩
        exact hcol1 i hpi (by omega)
  have hall_cols : ∀ k : ℕ, ∃ V : Matrix.unitaryGroup (Fin n) 𝕜,
      Joined U V ∧ ∀ i j : Fin n, j.1 < k → j.1 < i.1 → V.1 i j = 0 := by
    intro k
    induction k with
    | zero => exact ⟨U, Joined.refl U, fun _ _ h => by omega⟩
    | succ k ih =>
      obtain ⟨U0, hJ0, hprev0⟩ := ih
      by_cases hk : k < n
      · let p : Fin n := ⟨k, hk⟩
        obtain ⟨V, hJV, hprevV, hcolV⟩ := hcol_step p n U0 hprev0
        refine ⟨V, hJ0.trans hJV, fun i j hjk hji => ?_⟩
        by_cases hjeq : j.1 = k
        · have hjp : j = p := Fin.ext hjeq
          rw [hjp]; exact hcolV i (by dsimp [p]; omega) i.2
        · exact hprevV i j (by dsimp [p]; omega) hji
      · exact ⟨U0, hJ0, fun i j hjk hji => hprev0 i j (by have := j.2; omega) hji⟩
  obtain ⟨V, hJV, hupper⟩ := hall_cols n
  exact ⟨V, hJV, isDiagonal_of_upperTriangular_unitary V (fun i j hji => hupper i j j.2 hji)⟩

lemma conj_diagonal_unitary_diag (V : Matrix.unitaryGroup (Fin n) 𝕜)
    (hdiag : ∀ i j : Fin n, i ≠ j → V.1 i j = 0) (d : Fin n → ℝ) :
    HermitianMat.conj V (HermitianMat.diag d) = HermitianMat.diag d := by
  have hunit_diag : ∀ i : Fin n, V.1 i i * star (V.1 i i) = 1 := by
    intro i
    have hmul : V.1 * V.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp V.2
    have hii := congrFun (congrFun hmul i) i
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hii
    rw [Finset.sum_eq_single i] at hii
    · exact hii
    · intro k _ hki; rw [hdiag i k (Ne.symm hki), zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  apply Subtype.ext
  ext i j
  change (V.1 * Matrix.diagonal (fun k => (d k : 𝕜)) * V.1ᴴ) i j =
    Matrix.diagonal (fun k => (d k : 𝕜)) i j
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        calc V.1 i i * (d i : 𝕜) * star (V.1 i i)
            = (V.1 i i * star (V.1 i i)) * (d i : 𝕜) := by ring
          _ = (d i : 𝕜) := by rw [hunit_diag i, one_mul]
      · simp [hij]
    · intro k _ hki; rw [hdiag i k (Ne.symm hki), zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  · intro k _ hkj; simp only [Matrix.conjTranspose_apply]; rw [hdiag j k (Ne.symm hkj), star_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

/-! ### Output Words and Feasible Words (§1 Lemma 2) -/

lemma existsUnique_branch_of_isSpectralOpen (P : OddPosLeadPoly) {A : HermitianMat 𝕜 n}
    (hA : IsSpectralOpen P A) (i : Fin n) :
    ∃! k : Fin (P.numExtr + 1),
      ∃ m : Fin n, P.p.eval (HermitianMat.sortedEig A m) = HermitianMat.sortedEig (matPoly P A) i ∧
        HermitianMat.sortedEig A m ∈ P.openInterval k := by
  obtain ⟨m, hm⟩ := sortedEig_matPoly_mem P A i
  obtain ⟨k, hk, hk_uniq⟩ := P.mem_openInterval_of_not_localExtr (hA.1 m)
  refine ⟨k, ⟨m, hm.symm, hk⟩, ?_⟩
  rintro k' ⟨m', hm', hk'⟩
  have hmeq : HermitianMat.sortedEig A m' = HermitianMat.sortedEig A m := by
    by_contra hne
    exact hA.2 m' m hne (by rw [hm', hm])
  rw [hmeq] at hk'
  exact hk_uniq k' hk'

/-- The output word w : Fin n → Fin (P.numExtr + 1) of a matrix A ∈ { A | IsSpectralOpen P A }. -/
noncomputable def outputWord (P : OddPosLeadPoly) (A : HermitianMat 𝕜 n) :
    Fin n → Fin (P.numExtr + 1) :=
  letI := Classical.propDecidable
  if hA : IsSpectralOpen P A then
    fun i => Classical.choose (existsUnique_branch_of_isSpectralOpen P hA i).exists
  else fun _ => ⟨0, Nat.zero_lt_succ _⟩

lemma outputWord_spec (P : OddPosLeadPoly) {A : HermitianMat 𝕜 n} (hA : IsSpectralOpen P A) (i : Fin n) :
    ∃ m : Fin n, P.p.eval (HermitianMat.sortedEig A m) = HermitianMat.sortedEig (matPoly P A) i ∧
      HermitianMat.sortedEig A m ∈ P.openInterval (outputWord P A i) := by
  unfold outputWord
  rw [dite_eq_left hA]
  exact Classical.choose_spec (existsUnique_branch_of_isSpectralOpen P hA i).exists

lemma outputWord_unique (P : OddPosLeadPoly) {A : HermitianMat 𝕜 n} (hA : IsSpectralOpen P A)
    (i : Fin n) {k : Fin (P.numExtr + 1)} {m : Fin n}
    (hm : P.p.eval (HermitianMat.sortedEig A m) = HermitianMat.sortedEig (matPoly P A) i)
    (hk : HermitianMat.sortedEig A m ∈ P.openInterval k) :
    outputWord P A i = k := by
  have hspec := outputWord_spec P hA i
  exact (existsUnique_branch_of_isSpectralOpen P hA i).unique hspec ⟨m, hm, hk⟩

lemma sortedEig_matPoly_mem_openRange (P : OddPosLeadPoly) {A : HermitianMat 𝕜 n}
    (hA : IsSpectralOpen P A) (i : Fin n) :
    HermitianMat.sortedEig (matPoly P A) i ∈ openRange P (outputWord P A i) := by
  obtain ⟨m, hm, hk⟩ := outputWord_spec P hA i
  exact ⟨HermitianMat.sortedEig A m, hk, hm⟩

/-- A word w : Fin n → Fin (P.numExtr + 1) is feasible if there exists a monotone spectrum
y : Fin n → ℝ with y i ∈ openRange P (w i) and y i = y j → w i = w j. -/
def IsFeasibleWord (P : OddPosLeadPoly) (w : Fin n → Fin (P.numExtr + 1)) : Prop :=
  ∃ y : Fin n → ℝ, Monotone y ∧ (∀ i, y i ∈ openRange P (w i)) ∧ (∀ i j, y i = y j → w i = w j)

lemma isFeasibleWord_outputWord (P : OddPosLeadPoly) {A : HermitianMat 𝕜 n}
    (hA : IsSpectralOpen P A) : IsFeasibleWord P (outputWord P A) := by
  refine ⟨HermitianMat.sortedEig (matPoly P A), HermitianMat.sortedEig_monotone _,
    fun i => sortedEig_matPoly_mem_openRange P hA i, ?_⟩
  intro i j hij
  obtain ⟨m1, hm1, hk1⟩ := outputWord_spec P hA i
  obtain ⟨m2, hm2, hk2⟩ := outputWord_spec P hA j
  have hmeq : HermitianMat.sortedEig A m1 = HermitianMat.sortedEig A m2 := by
    by_contra hne
    exact hA.2 m1 m2 hne (by rw [hm1, hm2, hij])
  rw [hmeq] at hk1
  exact (P.mem_openInterval_of_not_localExtr (hA.1 m2)).unique hk1 hk2

lemma spectralOpen_of_feasible_witness (P : OddPosLeadPoly) {w : Fin n → Fin (P.numExtr + 1)}
    {y : Fin n → ℝ} (hy_mono : Monotone y) (hy_mem : ∀ i, y i ∈ openRange P (w i))
    (hy_inj : ∀ i j, y i = y j → w i = w j) (U : Matrix.unitaryGroup (Fin n) 𝕜) :
    let A := HermitianMat.conj U (HermitianMat.diag (fun i => invBranch P (w i) (y i)))
    IsSpectralOpen P A ∧ matPoly P A = HermitianMat.conj U (HermitianMat.diag y) ∧
      outputWord P A = w := by
  let x : Fin n → ℝ := fun i => invBranch P (w i) (y i)
  let A : HermitianMat 𝕜 n := HermitianMat.conj U (HermitianMat.diag x)
  have hmat : matPoly P A = HermitianMat.conj U (HermitianMat.diag y) := by
    dsimp only [A]
    rw [matPoly_conj, matPoly_diag]
    congr 2; funext i; exact eval_invBranch P (w i) (hy_mem i)
  have hY_eig : HermitianMat.sortedEig (matPoly P A) = y := by
    rw [hmat, sortedEig_conj, HermitianMat.sortedEig_diag hy_mono]
  have hA_eig_mem : ∀ k : Fin n, ∃ i : Fin n, HermitianMat.sortedEig A k = x i := by
    intro k
    have hconj_eig : HermitianMat.sortedEig A k = HermitianMat.sortedEig (HermitianMat.diag (𝕜 := 𝕜) x) k :=
      congrFun (sortedEig_conj U (HermitianMat.diag x)) k
    rw [hconj_eig]
    let D : HermitianMat 𝕜 n := HermitianMat.diag x
    let v := HermitianMat.sortedBasis D k
    have hv_ne : v ≠ 0 := (HermitianMat.sortedBasis D).orthonormal.ne_zero k
    let e := EuclideanSpace.basisFun (Fin n) 𝕜
    have hex : ∃ i : Fin n, ⟪e i, v⟫_𝕜 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hv_ne (by rw [← e.sum_repr' v]; simp [hall])
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, ?_⟩
    have hDv := HermitianMat.toEuclideanLin_sortedBasis D k
    have hDei : D.1.toEuclideanLin (e i) = (x i : 𝕜) • e i := by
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
  have hA_open : IsSpectralOpen P A := by
    constructor
    · intro k
      obtain ⟨i, hi⟩ := hA_eig_mem k
      rw [hi]
      exact P.no_localExtr_in_openInterval (w i) (invBranch_mem P (w i) (hy_mem i))
    · intro k1 k2 hne heq
      obtain ⟨i1, hi1⟩ := hA_eig_mem k1
      obtain ⟨i2, hi2⟩ := hA_eig_mem k2
      rw [hi1, hi2] at hne heq
      have hy12 : y i1 = y i2 := by
        rw [← eval_invBranch P (w i1) (hy_mem i1), ← eval_invBranch P (w i2) (hy_mem i2)]
        exact heq
      have hw12 : w i1 = w i2 := hy_inj i1 i2 hy12
      exact hne (by dsimp [x]; rw [hw12, hy12])
  have hword : outputWord P A = w := by
    funext i
    have hx_eig : ∃ m : Fin n, HermitianMat.sortedEig A m = x i := by
      have hD_eig : ∃ m : Fin n, HermitianMat.sortedEig (HermitianMat.diag (𝕜 := 𝕜) x) m = x i := by
        let D : HermitianMat 𝕜 n := HermitianMat.diag x
        let bD := HermitianMat.sortedBasis D
        let e := EuclideanSpace.basisFun (Fin n) 𝕜
        have hne0 : e i ≠ 0 := e.orthonormal.ne_zero i
        have hex : ∃ m : Fin n, ⟪bD m, e i⟫_𝕜 ≠ 0 := by
          by_contra hall; push Not at hall
          exact hne0 (by rw [← bD.sum_repr' (e i)]; simp [hall])
        obtain ⟨m, hm⟩ := hex
        refine ⟨m, ?_⟩
        have hDm := HermitianMat.toEuclideanLin_sortedBasis D m
        have hDei : D.1.toEuclideanLin (e i) = (x i : 𝕜) • e i := by
          ext j
          simp only [D, HermitianMat.diag, e, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
            PiLp.toLp_apply, Matrix.mulVec_diagonal, EuclideanSpace.basisFun_apply,
            PiLp.smul_apply, smul_eq_mul]
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr D.2) (bD m) (e i)
        rw [hDm, hDei, inner_smul_left, inner_smul_right] at hsym
        simp only [RCLike.conj_ofReal] at hsym
        exact RCLike.ofReal_injective (mul_right_cancel₀ hm hsym)
      obtain ⟨m, hm⟩ := hD_eig
      exact ⟨m, by rw [congrFun (sortedEig_conj U (HermitianMat.diag x)) m, hm]⟩
    obtain ⟨m, hm⟩ := hx_eig
    exact outputWord_unique P hA_open i
      (by rw [hm, hY_eig]; exact eval_invBranch P (w i) (hy_mem i))
      (by rw [hm]; exact invBranch_mem P (w i) (hy_mem i))
  exact ⟨hA_open, hmat, hword⟩

lemma eq_conj_invBranch_of_isSpectralOpen (P : OddPosLeadPoly) {A : HermitianMat 𝕜 n}
    (hA : IsSpectralOpen P A) :
    A = HermitianMat.conj (HermitianMat.sortedUnitary (matPoly P A))
      (HermitianMat.diag (fun i => invBranch P (outputWord P A i) (HermitianMat.sortedEig (matPoly P A) i))) := by
  let Y := matPoly P A
  let bY := HermitianMat.sortedBasis Y
  let bA := HermitianMat.sortedBasis A
  have hAeig : ∀ i : Fin n, A.1.toEuclideanLin (bY i) =
      ((invBranch P (outputWord P A i) (HermitianMat.sortedEig Y i) : ℝ) : 𝕜) • bY i := by
    intro i
    obtain ⟨m0, hm0, hk0⟩ := outputWord_spec P hA i
    have hinv_eq : invBranch P (outputWord P A i) (HermitianMat.sortedEig Y i) =
        HermitianMat.sortedEig A m0 := by
      rw [← hm0, invBranch_eval P (outputWord P A i) hk0]
    rw [hinv_eq]
    have hcoeff : ∀ m : Fin n, HermitianMat.sortedEig A m ≠ HermitianMat.sortedEig A m0 →
        ⟪bA m, bY i⟫_𝕜 = 0 := by
      intro m hmne
      by_contra hnz
      have hYbm := toEuclideanLin_matPoly_sortedBasis P A m
      have hYbi := HermitianMat.toEuclideanLin_sortedBasis Y i
      have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr Y.2) (bA m) (bY i)
      rw [hYbm, hYbi, inner_smul_left, inner_smul_right] at hsym
      simp only [RCLike.conj_ofReal] at hsym
      have hpeq : P.p.eval (HermitianMat.sortedEig A m) = HermitianMat.sortedEig Y i :=
        RCLike.ofReal_injective (mul_right_cancel₀ hnz hsym)
      exact hA.2 m m0 hmne (by rw [hpeq, hm0])
    have hexp : bY i = ∑ m : Fin n, ⟪bA m, bY i⟫_𝕜 • bA m := (bA.sum_repr' (bY i)).symm
    conv_lhs => rw [hexp]
    rw [map_sum]
    conv_rhs => rw [hexp]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, HermitianMat.toEuclideanLin_sortedBasis A m]
    by_cases hmeq : HermitianMat.sortedEig A m = HermitianMat.sortedEig A m0
    · rw [hmeq, smul_comm]
    · rw [hcoeff m hmeq, zero_smul, zero_smul, smul_zero]
  apply Subtype.ext
  apply Matrix.toEuclideanLin.injective
  apply bY.toBasis.ext
  intro i
  change A.1.toEuclideanLin (bY i) = _
  rw [hAeig i]
  have hU : (HermitianMat.sortedUnitary Y).1.toEuclideanLin (EuclideanSpace.basisFun (Fin n) 𝕜 i) = bY i := by
    ext j
    simp [HermitianMat.sortedUnitary, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      EuclideanSpace.basisFun_apply, Module.Basis.toMatrix_apply, bY]
  have hUstar : (HermitianMat.sortedUnitary Y).1ᴴ.toEuclideanLin (bY i) =
      EuclideanSpace.basisFun (Fin n) 𝕜 i := by
    have hmul : (HermitianMat.sortedUnitary Y).1ᴴ * (HermitianMat.sortedUnitary Y).1 = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (HermitianMat.sortedUnitary Y).2
    rw [← hU]
    have hact : (HermitianMat.sortedUnitary Y).1ᴴ.toEuclideanLin
        ((HermitianMat.sortedUnitary Y).1.toEuclideanLin (EuclideanSpace.basisFun (Fin n) 𝕜 i)) =
        ((HermitianMat.sortedUnitary Y).1ᴴ * (HermitianMat.sortedUnitary Y).1).toEuclideanLin
          (EuclideanSpace.basisFun (Fin n) 𝕜 i) := by
      ext j; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [hact, hmul]; simp
  let d := fun j => invBranch P (outputWord P A j) (HermitianMat.sortedEig Y j)
  have hact : ((HermitianMat.sortedUnitary Y).1 * Matrix.diagonal (fun j => (d j : 𝕜)) *
      (HermitianMat.sortedUnitary Y).1ᴴ).toEuclideanLin (bY i) =
      (HermitianMat.sortedUnitary Y).1.toEuclideanLin
        ((Matrix.diagonal (fun j => (d j : 𝕜))).toEuclideanLin
          ((HermitianMat.sortedUnitary Y).1ᴴ.toEuclideanLin (bY i))) := by
    ext j; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  change _ = ((HermitianMat.sortedUnitary Y).1 * Matrix.diagonal (fun j => (d j : 𝕜)) *
      (HermitianMat.sortedUnitary Y).1ᴴ).toEuclideanLin (bY i)
  rw [hact, hUstar]
  have hdiag : (Matrix.diagonal (fun j => (d j : 𝕜))).toEuclideanLin (EuclideanSpace.basisFun (Fin n) 𝕜 i) =
      (d i : 𝕜) • EuclideanSpace.basisFun (Fin n) 𝕜 i := by
    ext j
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec_diagonal,
      EuclideanSpace.basisFun_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [hdiag, map_smul, hU]

/-! ### Local Constancy of outputWord and Path-Connectedness of Fibers -/

lemma outputWord_eventually_eq (P : OddPosLeadPoly) (A : robustLocus (matPoly (𝕜 := 𝕜) (n := n) P)) :
    ∀ᶠ B : robustLocus (matPoly (𝕜 := 𝕜) (n := n) P) in 𝓝 A, outputWord P B.1 = outputWord P A.1 := by
  have hA : IsSpectralOpen P A.1 := (robustLocus_matPoly_eq (𝕜 := 𝕜) (n := n) P).subset A.2
  have hv_ex : ∀ m : Fin n, ∃ k : Fin (P.numExtr + 1), HermitianMat.sortedEig A.1 m ∈ P.openInterval k :=
    fun m => (P.mem_openInterval_of_not_localExtr (hA.1 m)).exists
  choose v hv using hv_ex
  have h1 : ∀ m : Fin n, ∀ᶠ B : robustLocus (matPoly (𝕜 := 𝕜) (n := n) P) in 𝓝 A,
      HermitianMat.sortedEig B.1 m ∈ P.openInterval (v m) := fun m =>
    ((HermitianMat.continuous_sortedEig m).comp continuous_subtypeVal).continuousAt.eventually
      ((P.isOpen_openInterval (v m)).mem_nhds (hv m))
  have h2 : ∀ (i m : Fin n),
      P.p.eval (HermitianMat.sortedEig A.1 m) ≠ HermitianMat.sortedEig (matPoly P A.1) i →
      ∀ᶠ B : robustLocus (matPoly (𝕜 := 𝕜) (n := n) P) in 𝓝 A,
        P.p.eval (HermitianMat.sortedEig B.1 m) ≠ HermitianMat.sortedEig (matPoly P B.1) i := by
    intro i m hne
    have hcont : Continuous (fun B : robustLocus (matPoly (𝕜 := 𝕜) (n := n) P) =>
        (P.p.eval (HermitianMat.sortedEig B.1 m), HermitianMat.sortedEig (matPoly P B.1) i)) :=
      (P.p.continuous.comp ((HermitianMat.continuous_sortedEig m).comp continuous_subtypeVal)).prodMk
        ((HermitianMat.continuous_sortedEig i).comp ((continuous_matPoly P).comp continuous_subtypeVal))
    exact hcont.continuousAt.eventually (isClosed_diagonal.isOpen_compl.mem_nhds hne)
  have hall2 : ∀ᶠ B : robustLocus (matPoly (𝕜 := 𝕜) (n := n) P) in 𝓝 A,
      ∀ i m : Fin n, P.p.eval (HermitianMat.sortedEig A.1 m) ≠ HermitianMat.sortedEig (matPoly P A.1) i →
        P.p.eval (HermitianMat.sortedEig B.1 m) ≠ HermitianMat.sortedEig (matPoly P B.1) i :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun m =>
      if hne : P.p.eval (HermitianMat.sortedEig A.1 m) ≠ HermitianMat.sortedEig (matPoly P A.1) i
      then (h2 i m hne).mono fun _ h _ => h
      else Filter.Eventually.of_forall fun _ h => absurd h hne
  filter_upwards [Filter.eventually_all.mpr h1, hall2] with B hB1 hB2
  have hB : IsSpectralOpen P B.1 := (robustLocus_matPoly_eq (𝕜 := 𝕜) (n := n) P).subset B.2
  funext i
  obtain ⟨m, hm, _⟩ := outputWord_spec P hB i
  have hmA : P.p.eval (HermitianMat.sortedEig A.1 m) = HermitianMat.sortedEig (matPoly P A.1) i := by
    by_contra hne
    exact hB2 i m hne hm
  have hBm_in : HermitianMat.sortedEig B.1 m ∈ P.openInterval (v m) := hB1 m
  have hwB : outputWord P B.1 i = v m := outputWord_unique P hB i hm hBm_in
  have hwA : outputWord P A.1 i = v m := outputWord_unique P hA i hmA (hv m)
  rw [hwB, hwA]

/-- outputWord P is constant on every connected component of robustLocus (matPoly P). -/
lemma outputWord_eq_of_connectedComponent {P : OddPosLeadPoly}
    {A B : robustLocus (matPoly (𝕜 := 𝕜) (n := n) P)}
    (hAB : connectedComponent A = connectedComponent B) :
    outputWord P A.1 = outputWord P B.1 := by
  let S : Set (robustLocus (matPoly (𝕜 := 𝕜) (n := n) P)) :=
    { C | outputWord P C.1 = outputWord P A.1 }
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro C hC
    filter_upwards [outputWord_eventually_eq P C] with D hD
    exact hD.trans hC
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro C hC
    filter_upwards [outputWord_eventually_eq P C] with D hD hDA
    exact hC (hD.symm.trans hDA)
  have hsub : connectedComponent A ⊆ S := by
    have hpre : IsPreconnected (connectedComponent A) := isPreconnected_connectedComponent
    rcases hpre.subset_or_subset hS_open hS_closed.isOpen_compl
        disjoint_compl_right (fun _ _ => em _) with h | h
    · exact h
    · exfalso; exact h mem_connectedComponent rfl
  have hBmem : B ∈ connectedComponent A := by rw [hAB]; exact mem_connectedComponent
  exact (hsub hBmem).symm

/-- Convexity of openRange P k. -/
lemma convex_openRange (P : OddPosLeadPoly) (k : Fin (P.numExtr + 1)) :
    Convex ℝ (openRange P k) := by
  have hpre : IsPreconnected (openRange P k) :=
    (P.isOrdConnected_openInterval k).isPreconnected.image P.p.eval P.p.continuous.continuousOn
  exact hpre.ordConnected.convex

/-- Each feasible word fiber { A : robustLocus (matPoly P) | outputWord P A = w } is path-connected. -/
lemma isPathConnected_wordFiber (P : OddPosLeadPoly) {w : Fin n → Fin (P.numExtr + 1)}
    (hw : IsFeasibleWord P w) :
    IsPathConnected { A : robustLocus (matPoly (𝕜 := 𝕜) (n := n) P) | outputWord P A.1 = w } := by
  obtain ⟨y0, hy0_mono, hy0_mem, hy0_inj⟩ := hw
  let A0_val : HermitianMat 𝕜 n := HermitianMat.diag (fun i => invBranch P (w i) (y0 i))
  have hA0_spec := spectralOpen_of_feasible_witness (𝕜 := 𝕜) P hy0_mono hy0_mem hy0_inj 1
  have hA0_eq : HermitianMat.conj (1 : Matrix.unitaryGroup (Fin n) 𝕜) A0_val = A0_val := by
    apply Subtype.ext; change (1 : Matrix (Fin n) (Fin n) 𝕜) * A0_val.1 * (1 : Matrix (Fin n) (Fin n) 𝕜)ᴴ = A0_val.1
    simp
  rw [hA0_eq] at hA0_spec
  have hA0_mem : A0_val ∈ robustLocus (matPoly (𝕜 := 𝕜) (n := n) P) := by
    rw [robustLocus_matPoly_eq]; exact hA0_spec.1
  let A0 : robustLocus (matPoly (𝕜 := 𝕜) (n := n) P) := ⟨A0_val, hA0_mem⟩
  refine ⟨A0, hA0_spec.2.2, ?_⟩
  intro ⟨A, hA_rob⟩ hAw
  have hA_open : IsSpectralOpen P A := by rwa [robustLocus_matPoly_eq] at hA_rob
  let Y := matPoly P A
  let y := HermitianMat.sortedEig Y
  have hy_mono : Monotone y := HermitianMat.sortedEig_monotone Y
  have hy_mem : ∀ i, y i ∈ openRange P (w i) := by
    intro i; rw [← hAw]; exact sortedEig_matPoly_mem_openRange P hA_open i
  have hy_inj : ∀ i j, y i = y j → w i = w j := by
    intro i j hij
    have hfeas := isFeasibleWord_outputWord P hA_open
    -- Directly:
    obtain ⟨m1, hm1, hk1⟩ := outputWord_spec P hA_open i
    obtain ⟨m2, hm2, hk2⟩ := outputWord_spec P hA_open j
    have hmeq : HermitianMat.sortedEig A m1 = HermitianMat.sortedEig A m2 := by
      by_contra hne
      exact hA_open.2 m1 m2 hne (by rw [hm1, hm2]; exact hij)
    rw [hmeq] at hk1
    have := (P.mem_openInterval_of_not_localExtr (hA_open.1 m2)).unique hk1 hk2
    rw [← hAw]; exact this
  let D_y : HermitianMat 𝕜 n := HermitianMat.diag (fun i => invBranch P (w i) (y i))
  have hA_eq : A = HermitianMat.conj (HermitianMat.sortedUnitary Y) D_y := by
    have h := eq_conj_invBranch_of_isSpectralOpen P hA_open
    dsimp only [D_y, Y, y]; rwa [hAw] at h
  obtain ⟨V, ⟨γU⟩, hVdiag⟩ := exists_joined_diagonal_unitary (HermitianMat.sortedUnitary Y)
  have hDy_spec := spectralOpen_of_feasible_witness (𝕜 := 𝕜) P hy_mono hy_mem hy_inj 1
  have hDy_rob : D_y ∈ robustLocus (matPoly (𝕜 := 𝕜) (n := n) P) := by
    rw [robustLocus_matPoly_eq]
    have h1 : HermitianMat.conj (1 : Matrix.unitaryGroup (Fin n) 𝕜) D_y = D_y := by
      apply Subtype.ext; change (1 : Matrix (Fin n) (Fin n) 𝕜) * D_y.1 * (1 : Matrix (Fin n) (Fin n) 𝕜)ᴴ = D_y.1
      simp
    have h2 := hDy_spec.1; rwa [h1] at h2
  let Dy : robustLocus (matPoly (𝕜 := 𝕜) (n := n) P) := ⟨D_y, hDy_rob⟩
  have hJ_unit : JoinedIn { B : robustLocus (matPoly (𝕜 := 𝕜) (n := n) P) | outputWord P B.1 = w } ⟨A, hA_rob⟩ Dy := by
    refine ⟨{
      toFun := fun t => ⟨HermitianMat.conj (γU t) D_y, by
        rw [robustLocus_matPoly_eq]
        exact (spectralOpen_of_feasible_witness (𝕜 := 𝕜) P hy_mono hy_mem hy_inj (γU t)).1⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        have hcontU : Continuous (fun t : I => (γU t).1) := continuous_subtypeVal.comp γU.continuous
        have hcontUstar : Continuous (fun t : I => (γU t).1ᴴ) :=
          continuous_pi fun i => continuous_pi fun j =>
            continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp hcontU))
        exact (hcontU.mul continuous_const).mul hcontUstar
      source' := by apply Subtype.ext; simp [hA_eq]
      target' := by
        apply Subtype.ext
        change HermitianMat.conj (γU 1) D_y = D_y
        rw [γU.target]
        exact conj_diagonal_unitary_diag V hVdiag _
    }, fun t => (spectralOpen_of_feasible_witness (𝕜 := 𝕜) P hy_mono hy_mem hy_inj (γU t)).2.2⟩
  have hJ_diag : JoinedIn { B : robustLocus (matPoly (𝕜 := 𝕜) (n := n) P) | outputWord P B.1 = w } Dy A0 := by
    have hyt_props : ∀ t : I,
        let yt : Fin n → ℝ := fun i => (1 - (t : ℝ)) * y i + (t : ℝ) * y0 i
        Monotone yt ∧ (∀ i, yt i ∈ openRange P (w i)) ∧ (∀ i j, yt i = yt j → w i = w j) := by
      intro t
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
      refine ⟨fun i j hij => add_le_add (mul_le_mul_of_nonneg_left (hy_mono hij) ht1)
          (mul_le_mul_of_nonneg_left (hy0_mono hij) ht0), ?_, ?_⟩
      · intro i
        exact (convex_openRange P (w i)) (hy_mem i) (hy0_mem i) ht1 ht0 (by ring)
      · intro i j heq
        by_contra hwne
        rcases lt_or_gt_of_ne (fun h : i = j => hwne (congrArg w h)) with hlt | hgt
        · have hy_lt : y i < y j := lt_of_le_of_ne (hy_mono (le_of_lt hlt)) (fun h => hwne (hy_inj i j h))
          have hy0_lt : y0 i < y0 j := lt_of_le_of_ne (hy0_mono (le_of_lt hlt)) (fun h => hwne (hy0_inj i j h))
          rcases eq_or_lt_of_le ht0 with ht0eq | ht0pos
          · rw [← ht0eq] at heq; linarith
          · have h1 : (1 - (t : ℝ)) * y i ≤ (1 - (t : ℝ)) * y j := mul_le_mul_of_nonneg_left (le_of_lt hy_lt) ht1
            have h2 : (t : ℝ) * y0 i < (t : ℝ) * y0 j := mul_lt_mul_of_pos_left hy0_lt ht0pos
            linarith
        · have hy_lt : y j < y i := lt_of_le_of_ne (hy_mono (le_of_lt hgt)) (fun h => hwne (hy_inj j i h).symm)
          have hy0_lt : y0 j < y0 i := lt_of_le_of_ne (hy0_mono (le_of_lt hgt)) (fun h => hwne (hy0_inj j i h).symm)
          rcases eq_or_lt_of_le ht0 with ht0eq | ht0pos
          · rw [← ht0eq] at heq; linarith
          · have h1 : (1 - (t : ℝ)) * y j ≤ (1 - (t : ℝ)) * y i := mul_le_mul_of_nonneg_left (le_of_lt hy_lt) ht1
            have h2 : (t : ℝ) * y0 j < (t : ℝ) * y0 i := mul_lt_mul_of_pos_left hy0_lt ht0pos
            linarith
    have hdiag_mem : ∀ t : I,
        HermitianMat.diag (𝕜 := 𝕜) (fun i => invBranch P (w i) ((1 - (t : ℝ)) * y i + (t : ℝ) * y0 i)) ∈
          robustLocus (matPoly (𝕜 := 𝕜) (n := n) P) ∧
        outputWord P (HermitianMat.diag (𝕜 := 𝕜) (fun i => invBranch P (w i) ((1 - (t : ℝ)) * y i + (t : ℝ) * y0 i))) = w := by
      intro t
      have ht := hyt_props t
      have hs := spectralOpen_of_feasible_witness (𝕜 := 𝕜) P ht.1 ht.2.1 ht.2.2 1
      have h1 : HermitianMat.conj (1 : Matrix.unitaryGroup (Fin n) 𝕜)
          (HermitianMat.diag (𝕜 := 𝕜) (fun i => invBranch P (w i) ((1 - (t : ℝ)) * y i + (t : ℝ) * y0 i))) =
          HermitianMat.diag (𝕜 := 𝕜) (fun i => invBranch P (w i) ((1 - (t : ℝ)) * y i + (t : ℝ) * y0 i)) := by
        apply Subtype.ext; change (1 : Matrix (Fin n) (Fin n) 𝕜) * _ * (1 : Matrix (Fin n) (Fin n) 𝕜)ᴴ = _; simp
      rw [h1] at hs
      exact ⟨by rw [robustLocus_matPoly_eq]; exact hs.1, hs.2.2⟩
    refine ⟨{
      toFun := fun t => ⟨HermitianMat.diag (fun i => invBranch P (w i) ((1 - (t : ℝ)) * y i + (t : ℝ) * y0 i)),
        (hdiag_mem t).1⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        refine continuous_pi fun i => continuous_pi fun j => ?_
        by_cases hij : i = j
        · subst hij
          have hcont_yt : Continuous (fun t : I => (1 - (t : ℝ)) * y i + (t : ℝ) * y0 i) :=
            ((continuous_const.sub continuous_subtypeVal).mul continuous_const).add
              (continuous_subtypeVal.mul continuous_const)
          have hcont_inv : Continuous (fun t : I => invBranch P (w i) ((1 - (t : ℝ)) * y i + (t : ℝ) * y0 i)) :=
            (continuousOn_invBranch P (w i)).comp_continuous hcont_yt fun t => (hyt_props t).2.1 i
          change Continuous (fun t : I => Matrix.diagonal (fun k => ((invBranch P (w k) ((1 - (t : ℝ)) * y k + (t : ℝ) * y0 k) : ℝ) : 𝕜)) i i)
          simp only [Matrix.diagonal_apply_eq]
          exact RCLike.continuous_ofReal.comp hcont_inv
        · change Continuous (fun t : I => Matrix.diagonal (fun k => ((invBranch P (w k) ((1 - (t : ℝ)) * y k + (t : ℝ) * y0 k) : ℝ) : 𝕜)) i j)
          simpa only [Matrix.diagonal_apply_ne _ hij] using (continuous_const : Continuous fun _ : I => (0 : 𝕜))
      source' := by apply Subtype.ext; apply Subtype.ext; ext i j; simp [Dy, D_y, HermitianMat.diag]
      target' := by apply Subtype.ext; apply Subtype.ext; ext i j; simp [A0, A0_val, HermitianMat.diag]
    }, fun t => (hdiag_mem t).2⟩
  exact (hJ_unit.trans hJ_diag).symm

/-! ### Lemma 2: Connected Components Bijection and Closed Output Formula Eq. (2) -/

/-- The word associated to a connected component c of robustLocus (matPoly P). -/
noncomputable def componentWord (P : OddPosLeadPoly)
    (c : ConnectedComponents (robustLocus (matPoly (𝕜 := 𝕜) (n := n) P))) :
    Fin n → Fin (P.numExtr + 1) :=
  Quot.lift (fun A : robustLocus (matPoly (𝕜 := 𝕜) (n := n) P) => outputWord P A.1)
    (fun _ _ h => outputWord_eq_of_connectedComponent h) c

lemma componentWord_mk (P : OddPosLeadPoly) (A : robustLocus (matPoly (𝕜 := 𝕜) (n := n) P)) :
    componentWord P (ConnectedComponents.mk A) = outputWord P A.1 := rfl

lemma isFeasibleWord_componentWord (P : OddPosLeadPoly)
    (c : ConnectedComponents (robustLocus (matPoly (𝕜 := 𝕜) (n := n) P))) :
    IsFeasibleWord P (componentWord P c) := by
  obtain ⟨A, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [componentWord_mk]
  have hA : IsSpectralOpen P A.1 := (robustLocus_matPoly_eq (𝕜 := 𝕜) (n := n) P).subset A.2
  exact isFeasibleWord_outputWord P hA

/-- Lemma 2 (Part 1): componentWord is a bijection from ConnectedComponents (robustLocus (matPoly P))
onto { w : Fin n → Fin (P.numExtr + 1) // IsFeasibleWord P w }. -/
theorem componentWord_bijective (P : OddPosLeadPoly) :
    Function.Bijective (fun c : ConnectedComponents (robustLocus (matPoly (𝕜 := 𝕜) (n := n) P)) =>
      (⟨componentWord P c, isFeasibleWord_componentWord P c⟩ :
        { w : Fin n → Fin (P.numExtr + 1) // IsFeasibleWord P w })) := by
  constructor
  · intro c1 c2 heq
    obtain ⟨A1, rfl⟩ := ConnectedComponents.surjective_coe c1
    obtain ⟨A2, rfl⟩ := ConnectedComponents.surjective_coe c2
    have hw : outputWord P A1.1 = outputWord P A2.1 := congrArg Subtype.val heq
    have hfeas : IsFeasibleWord P (outputWord P A1.1) := by
      have h1 : IsSpectralOpen P A1.1 := (robustLocus_matPoly_eq (𝕜 := 𝕜) (n := n) P).subset A1.2
      exact isFeasibleWord_outputWord P h1
    have hpc := isPathConnected_wordFiber (𝕜 := 𝕜) (n := n) P hfeas
    have hconn : IsPreconnected { B : robustLocus (matPoly (𝕜 := 𝕜) (n := n) P) | outputWord P B.1 = outputWord P A1.1 } :=
      hpc.isConnected.isPreconnected
    have hsub : { B : robustLocus (matPoly (𝕜 := 𝕜) (n := n) P) | outputWord P B.1 = outputWord P A1.1 } ⊆
        connectedComponent A1 :=
      hconn.subset_connectedComponent (show outputWord P A1.1 = outputWord P A1.1 from rfl)
    have hA2_mem : A2 ∈ connectedComponent A1 := hsub hw.symm
    exact ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq hA2_mem)
  · rintro ⟨w, hw⟩
    obtain ⟨y, hy_mono, hy_mem, hy_inj⟩ := hw
    have hs := spectralOpen_of_feasible_witness (𝕜 := 𝕜) P hy_mono hy_mem hy_inj 1
    let A_val := HermitianMat.conj (1 : Matrix.unitaryGroup (Fin n) 𝕜)
      (HermitianMat.diag (fun i => invBranch P (w i) (y i)))
    have hA_rob : A_val ∈ robustLocus (matPoly (𝕜 := 𝕜) (n := n) P) := by
      rw [robustLocus_matPoly_eq]; exact hs.1
    refine ⟨ConnectedComponents.mk ⟨A_val, hA_rob⟩, Subtype.ext hs.2.2⟩

instance finite_connectedComponents_matPoly (P : OddPosLeadPoly) :
    Finite (ConnectedComponents (robustLocus (matPoly (𝕜 := 𝕜) (n := n) P))) :=
  Finite.of_injective _ (componentWord_bijective (𝕜 := 𝕜) (n := n) P).1

/-- Helper: any point strictly between a ∈ (P.closedRange k).toSet and b ∈ openRange P k
lies in openRange P k. -/
lemma mem_openRange_of_between_closedRange (P : OddPosLeadPoly) (k : Fin (P.numExtr + 1))
    {a b z : ℝ} (ha : a ∈ (P.closedRange k).toSet) (hb : b ∈ openRange P k)
    (hz : (a < z ∧ z < b) ∨ (b < z ∧ z < a)) : z ∈ openRange P k := by
  obtain ⟨x0, hx0, hxb⟩ := hb
  rcases hz with ⟨haz, hzb⟩ | ⟨hbz, hza⟩
  · have hex_x1 : ∃ x1 ∈ P.openInterval k, P.p.eval x1 ≤ z := by
      unfold OddPosLeadPoly.closedRange ClosedInterval.toSet at ha
      simp only [Set.mem_ofPred_eq] at ha
      by_cases hk0 : k.1 = 0
      · rw [dite_eq_left hk0] at ha
        obtain ⟨M0, hM0⟩ := (Filter.tendsto_atBot.mp P.tendsto_atBot z).exists_forall_of_atBot
        let x1 := min M0 (x0 - 1)
        refine ⟨x1, ?_, hM0 x1 (min_le_left _ _)⟩
        unfold OddPosLeadPoly.openInterval at hx0 ⊢; dsimp only at hx0 ⊢
        rw [dite_eq_right (by omega : ¬ 0 < k.1)]
        exact ⟨EReal.bot_lt_coe x1, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith [min_le_right M0 (x0 - 1)])) hx0.2⟩
      · rw [dite_eq_right hk0] at ha
        by_cases h1 : k.1 < P.numExtr
        · rw [dite_eq_left h1] at ha; dsimp only at ha
          let xL := P.extrPt ⟨k.1 - 1, by have := k.2; omega⟩
          let xR := P.extrPt ⟨k.1, h1⟩
          have hmin_le : min (P.p.eval xL) (P.p.eval xR) < z := by
            have h1' : min ((P.p.eval xL : ℝ) : EReal) ((P.p.eval xR : ℝ) : EReal) ≤ (a : EReal) := ha.1
            rcases le_total (P.p.eval xL) (P.p.eval xR) with hle | hle
            · have : ((P.p.eval xL : ℝ) : EReal) ≤ (a : EReal) := by
                rwa [min_eq_left (EReal.coe_le_coe_iff.mpr hle)] at h1'
              rw [min_eq_left hle]; linarith [EReal.coe_le_coe_iff.mp this]
            · have : ((P.p.eval xR : ℝ) : EReal) ≤ (a : EReal) := by
                rwa [min_eq_right (EReal.coe_le_coe_iff.mpr hle)] at h1'
              rw [min_eq_right hle]; linarith [EReal.coe_le_coe_iff.mp this]
          rcases lt_or_ge (P.p.eval xL) z with hLz | hLz
          · have hxL_lt : xL < x0 := by
              unfold OddPosLeadPoly.openInterval at hx0; dsimp only at hx0
              have h := hx0.1; rw [dite_eq_left (by omega : 0 < k.1), EReal.coe_lt_coe_iff] at h; exact h
            have hcont : ContinuousAt P.p.eval xL := P.p.continuous.continuousAt
            obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
              (hcont.eventually (Iio_mem_nhds hLz))
            let x1 := xL + min (δ / 2) ((x0 - xL) / 2)
            refine ⟨x1, ?_, le_of_lt (hball (by
              rw [Real.dist_eq, show x1 - xL = min (δ / 2) ((x0 - xL) / 2) by ring,
                abs_of_pos (lt_min (half_pos hδ) (half_pos (by linarith)))]
              linarith [min_le_left (δ / 2) ((x0 - xL) / 2)]))⟩
            unfold OddPosLeadPoly.openInterval at hx0 ⊢; dsimp only at hx0 ⊢
            rw [dite_eq_left (by omega : 0 < k.1)]
            exact ⟨EReal.coe_lt_coe_iff.mpr (by linarith [lt_min (half_pos hδ) (half_pos (by linarith : 0 < x0 - xL))]),
              lt_trans (EReal.coe_lt_coe_iff.mpr (by linarith [min_le_right (δ / 2) ((x0 - xL) / 2)])) hx0.2⟩
          · have hRz : P.p.eval xR < z := by
              rcases min_cases (P.p.eval xL) (P.p.eval xR) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
            have hx0_lt : x0 < xR := by
              unfold OddPosLeadPoly.openInterval at hx0; dsimp only at hx0
              have h := hx0.2; rw [dite_eq_left h1, EReal.coe_lt_coe_iff] at h; exact h
            have hcont : ContinuousAt P.p.eval xR := P.p.continuous.continuousAt
            obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
              (hcont.eventually (Iio_mem_nhds hRz))
            let x1 := xR - min (δ / 2) ((xR - x0) / 2)
            refine ⟨x1, ?_, le_of_lt (hball (by
              rw [Real.dist_eq, show x1 - xR = -(min (δ / 2) ((xR - x0) / 2)) by ring,
                abs_neg, abs_of_pos (lt_min (half_pos hδ) (half_pos (by linarith)))]
              linarith [min_le_left (δ / 2) ((xR - x0) / 2)]))⟩
            unfold OddPosLeadPoly.openInterval at hx0 ⊢; dsimp only at hx0 ⊢
            rw [dite_eq_left h1]
            exact ⟨lt_trans hx0.1 (EReal.coe_lt_coe_iff.mpr (by linarith [min_le_right (δ / 2) ((xR - x0) / 2)])),
              EReal.coe_lt_coe_iff.mpr (by linarith [lt_min (half_pos hδ) (half_pos (by linarith : 0 < xR - x0))])⟩
        · rw [dite_eq_right h1] at ha; dsimp only at ha
          let xL := P.extrPt ⟨P.numExtr - 1, by omega⟩
          have hLz : P.p.eval xL < z := by
            have h1' : ((P.p.eval xL : ℝ) : EReal) ≤ (a : EReal) := ha.1
            rw [EReal.coe_le_coe_iff] at h1'; linarith
          have hxL_lt : xL < x0 := by
            unfold OddPosLeadPoly.openInterval at hx0; dsimp only at hx0
            have h := hx0.1; rw [dite_eq_left (by omega : 0 < k.1), EReal.coe_lt_coe_iff] at h
            have hidx : (⟨k.1 - 1, by have := k.2; omega⟩ : Fin P.numExtr) = ⟨P.numExtr - 1, by omega⟩ :=
              Fin.ext (by dsimp; have := k.2; omega)
            rwa [hidx] at h
          have hcont : ContinuousAt P.p.eval xL := P.p.continuous.continuousAt
          obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
            (hcont.eventually (Iio_mem_nhds hLz))
          let x1 := xL + min (δ / 2) ((x0 - xL) / 2)
          refine ⟨x1, ?_, le_of_lt (hball (by
            rw [Real.dist_eq, show x1 - xL = min (δ / 2) ((x0 - xL) / 2) by ring,
              abs_of_pos (lt_min (half_pos hδ) (half_pos (by linarith)))]
            linarith [min_le_left (δ / 2) ((x0 - xL) / 2)]))⟩
          unfold OddPosLeadPoly.openInterval at hx0 ⊢; dsimp only at hx0 ⊢
          rw [dite_eq_left (by omega : 0 < k.1)]
          have hidx : (⟨k.1 - 1, by have := k.2; omega⟩ : Fin P.numExtr) = ⟨P.numExtr - 1, by omega⟩ :=
            Fin.ext (by dsimp; have := k.2; omega)
          rw [hidx]
          exact ⟨EReal.coe_lt_coe_iff.mpr (by linarith [lt_min (half_pos hδ) (half_pos (by linarith : 0 < x0 - xL))]),
            lt_trans (EReal.coe_lt_coe_iff.mpr (by linarith [min_le_right (δ / 2) ((x0 - xL) / 2)])) hx0.2⟩
    obtain ⟨x1, hx1, hx1z⟩ := hex_x1
    rcases le_total x1 x0 with hle | hle
    · obtain ⟨x2, hx2, hx2z⟩ := intermediate_value_Icc hle P.p.continuous.continuousOn ⟨hx1z, by have hxb' : P.p.eval x0 = b := hxb; linarith⟩
      exact ⟨x2, (P.isOrdConnected_openInterval k).out hx1 hx0 hx2, hx2z⟩
    · obtain ⟨x2, hx2, hx2z⟩ := intermediate_value_Icc' hle P.p.continuous.continuousOn ⟨hx1z, by have hxb' : P.p.eval x0 = b := hxb; linarith⟩
      exact ⟨x2, (P.isOrdConnected_openInterval k).out hx0 hx1 hx2, hx2z⟩
  · have hex_x1 : ∃ x1 ∈ P.openInterval k, z ≤ P.p.eval x1 := by
      unfold OddPosLeadPoly.closedRange ClosedInterval.toSet at ha
      simp only [Set.mem_ofPred_eq] at ha
      by_cases hk0 : k.1 = 0
      · rw [dite_eq_left hk0] at ha
        by_cases h1 : 0 < P.numExtr
        · rw [dite_eq_left h1] at ha; dsimp only at ha
          let xR := P.extrPt ⟨0, h1⟩
          have hRz : z < P.p.eval xR := by
            have h2' : (a : EReal) ≤ ((P.p.eval xR : ℝ) : EReal) := ha.2
            rw [EReal.coe_le_coe_iff] at h2'; linarith
          have hx0_lt : x0 < xR := by
            unfold OddPosLeadPoly.openInterval at hx0; dsimp only at hx0
            have h := hx0.2; rw [dite_eq_left (by omega : k.1 < P.numExtr), EReal.coe_lt_coe_iff] at h
            have hidx : (⟨k.1, by omega⟩ : Fin P.numExtr) = ⟨0, h1⟩ := Fin.ext hk0
            rwa [hidx] at h
          have hcont : ContinuousAt P.p.eval xR := P.p.continuous.continuousAt
          obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
            (hcont.eventually (Ioi_mem_nhds hRz))
          let x1 := xR - min (δ / 2) ((xR - x0) / 2)
          refine ⟨x1, ?_, le_of_lt (hball (by
            rw [Real.dist_eq, show x1 - xR = -(min (δ / 2) ((xR - x0) / 2)) by ring,
              abs_neg, abs_of_pos (lt_min (half_pos hδ) (half_pos (by linarith)))]
            linarith [min_le_left (δ / 2) ((xR - x0) / 2)]))⟩
          unfold OddPosLeadPoly.openInterval at hx0 ⊢; dsimp only at hx0 ⊢
          rw [dite_eq_left (by omega : k.1 < P.numExtr)]
          have hidx : (⟨k.1, by omega⟩ : Fin P.numExtr) = ⟨0, h1⟩ := Fin.ext hk0
          rw [hidx]
          exact ⟨lt_trans hx0.1 (EReal.coe_lt_coe_iff.mpr (by linarith [min_le_right (δ / 2) ((xR - x0) / 2)])),
            EReal.coe_lt_coe_iff.mpr (by linarith [lt_min (half_pos hδ) (half_pos (by linarith : 0 < xR - x0))])⟩
        · rw [dite_eq_right h1] at ha
          obtain ⟨M0, hM0⟩ := (Filter.tendsto_atTop.mp P.tendsto_atTop z).exists_forall_of_atTop
          let x1 := max M0 (x0 + 1)
          refine ⟨x1, ?_, hM0 x1 (le_max_left _ _)⟩
          unfold OddPosLeadPoly.openInterval at hx0 ⊢; dsimp only at hx0 ⊢
          rw [dite_eq_right (by omega : ¬ k.1 < P.numExtr)]
          exact ⟨lt_of_lt_of_le hx0.1 (EReal.coe_le_coe_iff.mpr (by linarith [le_max_right M0 (x0 + 1)])), EReal.coe_lt_top x1⟩
      · rw [dite_eq_right hk0] at ha
        by_cases h1 : k.1 < P.numExtr
        · rw [dite_eq_left h1] at ha; dsimp only at ha
          let xL := P.extrPt ⟨k.1 - 1, by have := k.2; omega⟩
          let xR := P.extrPt ⟨k.1, h1⟩
          have hmax_gt : z < max (P.p.eval xL) (P.p.eval xR) := by
            have h2' : (a : EReal) ≤ max ((P.p.eval xL : ℝ) : EReal) ((P.p.eval xR : ℝ) : EReal) := ha.2
            rcases le_total (P.p.eval xL) (P.p.eval xR) with hle | hle
            · have : (a : EReal) ≤ ((P.p.eval xR : ℝ) : EReal) := by
                rwa [max_eq_right (EReal.coe_le_coe_iff.mpr hle)] at h2'
              rw [max_eq_right hle]; linarith [EReal.coe_le_coe_iff.mp this]
            · have : (a : EReal) ≤ ((P.p.eval xL : ℝ) : EReal) := by
                rwa [max_eq_left (EReal.coe_le_coe_iff.mpr hle)] at h2'
              rw [max_eq_left hle]; linarith [EReal.coe_le_coe_iff.mp this]
          rcases lt_or_ge z (P.p.eval xL) with hLz | hLz
          · have hxL_lt : xL < x0 := by
              unfold OddPosLeadPoly.openInterval at hx0; dsimp only at hx0
              have h := hx0.1; rw [dite_eq_left (by omega : 0 < k.1), EReal.coe_lt_coe_iff] at h; exact h
            have hcont : ContinuousAt P.p.eval xL := P.p.continuous.continuousAt
            obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
              (hcont.eventually (Ioi_mem_nhds hLz))
            let x1 := xL + min (δ / 2) ((x0 - xL) / 2)
            refine ⟨x1, ?_, le_of_lt (hball (by
              rw [Real.dist_eq, show x1 - xL = min (δ / 2) ((x0 - xL) / 2) by ring,
                abs_of_pos (lt_min (half_pos hδ) (half_pos (by linarith)))]
              linarith [min_le_left (δ / 2) ((x0 - xL) / 2)]))⟩
            unfold OddPosLeadPoly.openInterval at hx0 ⊢; dsimp only at hx0 ⊢
            rw [dite_eq_left (by omega : 0 < k.1)]
            exact ⟨EReal.coe_lt_coe_iff.mpr (by linarith [lt_min (half_pos hδ) (half_pos (by linarith : 0 < x0 - xL))]),
              lt_trans (EReal.coe_lt_coe_iff.mpr (by linarith [min_le_right (δ / 2) ((x0 - xL) / 2)])) hx0.2⟩
          · have hRz : z < P.p.eval xR := by
              rcases max_cases (P.p.eval xL) (P.p.eval xR) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
            have hx0_lt : x0 < xR := by
              unfold OddPosLeadPoly.openInterval at hx0; dsimp only at hx0
              have h := hx0.2; rw [dite_eq_left h1, EReal.coe_lt_coe_iff] at h; exact h
            have hcont : ContinuousAt P.p.eval xR := P.p.continuous.continuousAt
            obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
              (hcont.eventually (Ioi_mem_nhds hRz))
            let x1 := xR - min (δ / 2) ((xR - x0) / 2)
            refine ⟨x1, ?_, le_of_lt (hball (by
              rw [Real.dist_eq, show x1 - xR = -(min (δ / 2) ((xR - x0) / 2)) by ring,
                abs_neg, abs_of_pos (lt_min (half_pos hδ) (half_pos (by linarith)))]
              linarith [min_le_left (δ / 2) ((xR - x0) / 2)]))⟩
            unfold OddPosLeadPoly.openInterval at hx0 ⊢; dsimp only at hx0 ⊢
            rw [dite_eq_left h1]
            exact ⟨lt_trans hx0.1 (EReal.coe_lt_coe_iff.mpr (by linarith [min_le_right (δ / 2) ((xR - x0) / 2)])),
              EReal.coe_lt_coe_iff.mpr (by linarith [lt_min (half_pos hδ) (half_pos (by linarith : 0 < xR - x0))])⟩
        · rw [dite_eq_right h1] at ha
          obtain ⟨M0, hM0⟩ := (Filter.tendsto_atTop.mp P.tendsto_atTop z).exists_forall_of_atTop
          let x1 := max M0 (x0 + 1)
          refine ⟨x1, ?_, hM0 x1 (le_max_left _ _)⟩
          unfold OddPosLeadPoly.openInterval at hx0 ⊢; dsimp only at hx0 ⊢
          rw [dite_eq_right h1]
          exact ⟨lt_of_lt_of_le hx0.1 (EReal.coe_le_coe_iff.mpr (by linarith [le_max_right M0 (x0 + 1)])), EReal.coe_lt_top x1⟩
    obtain ⟨x1, hx1, hx1z⟩ := hex_x1
    rcases le_total x0 x1 with hle | hle
    · obtain ⟨x2, hx2, hx2z⟩ := intermediate_value_Icc hle P.p.continuous.continuousOn ⟨by have hxb' : P.p.eval x0 = b := hxb; linarith, hx1z⟩
      exact ⟨x2, (P.isOrdConnected_openInterval k).out hx0 hx1 hx2, hx2z⟩
    · obtain ⟨x2, hx2, hx2z⟩ := intermediate_value_Icc' hle P.p.continuous.continuousOn ⟨by have hxb' : P.p.eval x0 = b := hxb; linarith, hx1z⟩
      exact ⟨x2, (P.isOrdConnected_openInterval k).out hx1 hx0 hx2, hx2z⟩

/-- Lemma 2 (Part 2, Eq. (2) of MATRIX-POLYNOMIAL.md):
For each connected component c of robustLocus (matPoly P) with output word w = componentWord P c,
the closed output set closure (matPoly P '' componentSet (matPoly P) c) equals
{ Y : HermitianMat 𝕜 n | ∀ i, sortedEig Y i ∈ (P.closedRange (w i)).toSet }. -/
theorem closedOutput_component_eq (P : OddPosLeadPoly)
    (c : ConnectedComponents (robustLocus (matPoly (𝕜 := 𝕜) (n := n) P))) :
    closure (matPoly (𝕜 := 𝕜) (n := n) P '' componentSet (matPoly (𝕜 := 𝕜) (n := n) P) c) =
      { Y : HermitianMat 𝕜 n | ∀ i : Fin n,
        HermitianMat.sortedEig Y i ∈ (P.closedRange (componentWord P c i)).toSet } := by
  let w := componentWord P c
  have hw : IsFeasibleWord P w := isFeasibleWord_componentWord P c
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ ?_
    · rintro _ ⟨A, ⟨hA_rob, hAc⟩, rfl⟩ i
      have hA_open : IsSpectralOpen P A := by rwa [robustLocus_matPoly_eq] at hA_rob
      have hwA : outputWord P A = w := by
        dsimp only [w]
        rw [← hAc, componentWord_mk]
      have hmem := sortedEig_matPoly_mem_openRange P hA_open i
      rw [hwA] at hmem
      exact openRange_subset_closedRange P (w i) hmem
    · have heq : { Y : HermitianMat 𝕜 n | ∀ i : Fin n,
          HermitianMat.sortedEig Y i ∈ (P.closedRange (w i)).toSet } =
          ⋂ i : Fin n, (fun Y : HermitianMat 𝕜 n => HermitianMat.sortedEig Y i) ⁻¹'
            (P.closedRange (w i)).toSet := by
        ext Y; simp
      rw [heq]
      refine isClosed_iInter fun i =>
        (P.closedRange (w i)).isClosed_toSet.preimage (HermitianMat.continuous_sortedEig i)
  · intro Y hY
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨y0, hy0_mono, hy0_mem, hy0_inj⟩ := hw
    let y := HermitianMat.sortedEig Y
    have hy_mono : Monotone y := HermitianMat.sortedEig_monotone Y
    let M : ℝ := ∑ i : Fin n, |y0 i - y i|
    have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
    let t : ℝ := min 1 (ε / (2 * (M + 1)))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hε (by linarith))
    have ht_le1 : t ≤ 1 := min_le_left _ _
    let yt : Fin n → ℝ := fun i => (1 - t) * y i + t * y0 i
    have hyt_mono : Monotone yt := fun i j hij =>
      add_le_add (mul_le_mul_of_nonneg_left (hy_mono hij) (sub_nonneg.mpr ht_le1))
        (mul_le_mul_of_nonneg_left (hy0_mono hij) (le_of_lt ht_pos))
    have hyt_mem : ∀ i : Fin n, yt i ∈ openRange P (w i) := by
      intro i
      rcases eq_or_lt_of_le ht_le1 with ht1 | ht_lt1
      · have : yt i = y0 i := by dsimp [yt]; rw [ht1]; ring
        rw [this]; exact hy0_mem i
      · rcases lt_trichotomy (y i) (y0 i) with hlt | heq | hgt
        · exact mem_openRange_of_between_closedRange P (w i) (hY i) (hy0_mem i)
            (Or.inl ⟨by dsimp [yt]; nlinarith, by dsimp [yt]; nlinarith⟩)
        · have : yt i = y0 i := by dsimp [yt]; rw [heq]; ring
          rw [this]; exact hy0_mem i
        · exact mem_openRange_of_between_closedRange P (w i) (hY i) (hy0_mem i)
            (Or.inr ⟨by dsimp [yt]; nlinarith, by dsimp [yt]; nlinarith⟩)
    have hyt_inj : ∀ i j : Fin n, yt i = yt j → w i = w j := by
      intro i j heq
      by_contra hwne
      rcases lt_or_gt_of_ne (fun h : i = j => hwne (congrArg w h)) with hlt | hgt
      · have hy_le : y i ≤ y j := hy_mono (le_of_lt hlt)
        have hy0_lt : y0 i < y0 j := lt_of_le_of_ne (hy0_mono (le_of_lt hlt)) (fun h => hwne (hy0_inj i j h))
        have h1 : (1 - t) * y i ≤ (1 - t) * y j := mul_le_mul_of_nonneg_left hy_le (sub_nonneg.mpr ht_le1)
        have h2 : t * y0 i < t * y0 j := mul_lt_mul_of_pos_left hy0_lt ht_pos
        linarith
      · have hy_le : y j ≤ y i := hy_mono (le_of_lt hgt)
        have hy0_lt : y0 j < y0 i := lt_of_le_of_ne (hy0_mono (le_of_lt hgt)) (fun h => hwne (hy0_inj j i h).symm)
        have h1 : (1 - t) * y j ≤ (1 - t) * y i := mul_le_mul_of_nonneg_left hy_le (sub_nonneg.mpr ht_le1)
        have h2 : t * y0 j < t * y0 i := mul_lt_mul_of_pos_left hy0_lt ht_pos
        linarith
    let U := HermitianMat.sortedUnitary Y
    let At := HermitianMat.conj U (HermitianMat.diag (fun i => invBranch P (w i) (yt i)))
    have hAt := spectralOpen_of_feasible_witness (𝕜 := 𝕜) P hyt_mono hyt_mem hyt_inj U
    have hAt_rob : At ∈ robustLocus (matPoly (𝕜 := 𝕜) (n := n) P) := by
      rw [robustLocus_matPoly_eq]; exact hAt.1
    have hAt_comp : ConnectedComponents.mk ⟨At, hAt_rob⟩ = c := by
      apply (componentWord_bijective (𝕜 := 𝕜) (n := n) P).1
      apply Subtype.ext
      change componentWord P (ConnectedComponents.mk ⟨At, hAt_rob⟩) = w
      rw [componentWord_mk]; exact hAt.2.2
    refine ⟨matPoly P At, ⟨At, ⟨hAt_rob, hAt_comp⟩, rfl⟩, ?_⟩
    rw [dist_comm, Subtype.dist_eq, dist_eq_norm, hAt.2.1]
    have hY_eq : Y = HermitianMat.conj U (HermitianMat.diag y) := HermitianMat.spectral_eq_conj_sortedDiag Y
    conv_lhs => rw [hY_eq]
    have hsub : (HermitianMat.conj U (HermitianMat.diag yt)).1 - (HermitianMat.conj U (HermitianMat.diag y)).1 =
        (HermitianMat.conj U (HermitianMat.diag (fun i => yt i - y i))).1 := by
      simp only [HermitianMat.conj, HermitianMat.diag]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hsub, HermitianMat.opNorm_conj]
    have hnorm_le : ‖(HermitianMat.diag (𝕜 := 𝕜) (fun i => yt i - y i)).1‖ ≤ ε / 2 := by
      rw [HermitianMat.opNorm_le_iff _ (by linarith)]
      intro k
      have heig_mem : ∃ i : Fin n, HermitianMat.sortedEig (HermitianMat.diag (𝕜 := 𝕜) (fun j => yt j - y j)) k = yt i - y i := by
        let D : HermitianMat 𝕜 n := HermitianMat.diag (fun j => yt j - y j)
        let v := HermitianMat.sortedBasis D k
        have hv_ne : v ≠ 0 := (HermitianMat.sortedBasis D).orthonormal.ne_zero k
        let e := EuclideanSpace.basisFun (Fin n) 𝕜
        have hex : ∃ i : Fin n, ⟪e i, v⟫_𝕜 ≠ 0 := by
          by_contra hall; push Not at hall
          exact hv_ne (by rw [← e.sum_repr' v]; simp [hall])
        obtain ⟨i, hi⟩ := hex
        refine ⟨i, ?_⟩
        have hDv := HermitianMat.toEuclideanLin_sortedBasis D k
        have hDei : D.1.toEuclideanLin (e i) = ((yt i - y i : ℝ) : 𝕜) • e i := by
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
      rw [hi, show yt i - y i = t * (y0 i - y i) by dsimp [yt]; ring, abs_mul, abs_of_pos ht_pos]
      have hi_le : |y0 i - y i| ≤ M :=
        Finset.single_le_sum (f := fun j => |y0 j - y j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      have ht_le : t ≤ ε / (2 * (M + 1)) := min_le_right _ _
      calc t * |y0 i - y i| ≤ (ε / (2 * (M + 1))) * M :=
            mul_le_mul ht_le hi_le (abs_nonneg _) (div_nonneg (le_of_lt hε) (by linarith))
        _ ≤ (ε / (2 * (M + 1))) * (M + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (le_of_lt hε) (by linarith))
        _ = ε / 2 := by field_simp [show (M + 1 : ℝ) ≠ 0 by linarith]
    linarith

end StructureCompetition.MatrixPolynomial
