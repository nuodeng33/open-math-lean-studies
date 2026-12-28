module

public import StructureCompetition.MatrixPolynomial.SpectralLocus
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Open Locus and Robust Locus of Matrix Polynomials (§1 Lemma 1)

Formalizes Lemma 1 of MATRIX-POLYNOMIAL.md:
- Continuous scalar local inverses invBranch P k on each open branch range
  openRange P k = P.p.eval '' P.openInterval k.
- The spectral open-locus condition IsSpectralOpen P A:
  (1) no eigenvalue of A is a local extremum of P.p, and
  (2) distinct eigenvalues of A have distinct images under P.p.
- Proof of Lemma 1:
  robustLocus (matPoly P) = openLocus (matPoly P) = { A | IsSpectralOpen P A }.
-/

@[expose] public section

namespace StructureCompetition.MatrixPolynomial

open Matrix Polynomial Set Filter Topology Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-! ### Open Branch Ranges and Continuous Scalar Local Inverses -/

/-- The open image J_k = P.p(I_k) of the k-th monotone branch. -/
noncomputable def openRange (P : OddPosLeadPoly) (k : Fin (P.numExtr + 1)) : Set ℝ :=
  P.p.eval '' P.openInterval k

lemma isOpen_openRange (P : OddPosLeadPoly) (k : Fin (P.numExtr + 1)) :
    IsOpen (openRange P k) := by
  rw [Metric.isOpen_iff]
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (P.isOpen_openInterval k) x hx
  have hxL : x - δ / 2 ∈ P.openInterval k :=
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith)
  have hxR : x + δ / 2 ∈ P.openInterval k :=
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  have hsub : Set.Icc (x - δ / 2) (x + δ / 2) ⊆ P.openInterval k :=
    (P.isOrdConnected_openInterval k).out hxL hxR
  rcases Nat.even_or_odd k.1 with hev | hodd
  · have hmono := (P.branch_monotonicity k).1 hev
    have hlt1 : P.p.eval (x - δ / 2) < P.p.eval x := hmono hxL hx (by linarith)
    have hlt2 : P.p.eval x < P.p.eval (x + δ / 2) := hmono hx hxR (by linarith)
    let ε := min (P.p.eval x - P.p.eval (x - δ / 2)) (P.p.eval (x + δ / 2) - P.p.eval x)
    refine ⟨ε, lt_min (by linarith) (by linarith), fun z hz => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hz
    have hz_in : z ∈ Set.Icc (P.p.eval (x - δ / 2)) (P.p.eval (x + δ / 2)) :=
      ⟨by linarith [(abs_lt.mp hz).1, min_le_left (P.p.eval x - P.p.eval (x - δ / 2)) (P.p.eval (x + δ / 2) - P.p.eval x)],
       by linarith [(abs_lt.mp hz).2, min_le_right (P.p.eval x - P.p.eval (x - δ / 2)) (P.p.eval (x + δ / 2) - P.p.eval x)]⟩
    obtain ⟨t, ht, htz⟩ := intermediate_value_Icc (by linarith : x - δ / 2 ≤ x + δ / 2)
      P.p.continuous.continuousOn hz_in
    exact ⟨t, hsub ht, htz⟩
  · have hanti := (P.branch_monotonicity k).2 hodd
    have hlt1 : P.p.eval x < P.p.eval (x - δ / 2) := hanti hxL hx (by linarith)
    have hlt2 : P.p.eval (x + δ / 2) < P.p.eval x := hanti hx hxR (by linarith)
    let ε := min (P.p.eval (x - δ / 2) - P.p.eval x) (P.p.eval x - P.p.eval (x + δ / 2))
    refine ⟨ε, lt_min (by linarith) (by linarith), fun z hz => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hz
    have hz_in : z ∈ Set.Icc (P.p.eval (x + δ / 2)) (P.p.eval (x - δ / 2)) :=
      ⟨by linarith [(abs_lt.mp hz).1, min_le_right (P.p.eval (x - δ / 2) - P.p.eval x) (P.p.eval x - P.p.eval (x + δ / 2))],
       by linarith [(abs_lt.mp hz).2, min_le_left (P.p.eval (x - δ / 2) - P.p.eval x) (P.p.eval x - P.p.eval (x + δ / 2))]⟩
    obtain ⟨t, ht, htz⟩ := intermediate_value_Icc' (by linarith : x - δ / 2 ≤ x + δ / 2)
      P.p.continuous.continuousOn hz_in
    exact ⟨t, hsub ht, htz⟩

lemma injOn_openInterval (P : OddPosLeadPoly) (k : Fin (P.numExtr + 1)) :
    Set.InjOn P.p.eval (P.openInterval k) := by
  rcases Nat.even_or_odd k.1 with hev | hodd
  · exact ((P.branch_monotonicity k).1 hev).injOn
  · exact ((P.branch_monotonicity k).2 hodd).injOn

/-- Scalar inverse invBranch P k : ℝ → ℝ of P.p on openRange P k. -/
noncomputable def invBranch (P : OddPosLeadPoly) (k : Fin (P.numExtr + 1)) (y : ℝ) : ℝ :=
  letI := Classical.propDecidable
  if h : y ∈ openRange P k then Classical.choose h else 0

lemma invBranch_mem (P : OddPosLeadPoly) (k : Fin (P.numExtr + 1)) {y : ℝ}
    (hy : y ∈ openRange P k) : invBranch P k y ∈ P.openInterval k := by
  unfold invBranch
  rw [dite_eq_left hy]
  exact (Classical.choose_spec hy).1

lemma eval_invBranch (P : OddPosLeadPoly) (k : Fin (P.numExtr + 1)) {y : ℝ}
    (hy : y ∈ openRange P k) : P.p.eval (invBranch P k y) = y := by
  unfold invBranch
  rw [dite_eq_left hy]
  exact (Classical.choose_spec hy).2

lemma invBranch_eval (P : OddPosLeadPoly) (k : Fin (P.numExtr + 1)) {x : ℝ}
    (hx : x ∈ P.openInterval k) : invBranch P k (P.p.eval x) = x := by
  have hy : P.p.eval x ∈ openRange P k := ⟨x, hx, rfl⟩
  exact injOn_openInterval P k (invBranch_mem P k hy) hx (eval_invBranch P k hy)

/-- Continuity of invBranch P k on openRange P k. -/
lemma continuousOn_invBranch (P : OddPosLeadPoly) (k : Fin (P.numExtr + 1)) :
    ContinuousOn (invBranch P k) (openRange P k) := by
  intro y hy
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let x := invBranch P k y
  have hx : x ∈ P.openInterval k := invBranch_mem P k hy
  obtain ⟨δ0, hδ0, hball⟩ := Metric.isOpen_iff.mp (P.isOpen_openInterval k) x hx
  let δ := min (δ0 / 2) (ε / 2)
  have hδ : 0 < δ := lt_min (half_pos hδ0) (half_pos hε)
  have hxL : x - δ ∈ P.openInterval k :=
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith [min_le_left (δ0 / 2) (ε / 2)])
  have hxR : x + δ ∈ P.openInterval k :=
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith [min_le_left (δ0 / 2) (ε / 2)])
  rcases Nat.even_or_odd k.1 with hev | hodd
  · have hmono := (P.branch_monotonicity k).1 hev
    have hlt1 : P.p.eval (x - δ) < y := by rw [← eval_invBranch P k hy]; exact hmono hxL hx (by linarith)
    have hlt2 : y < P.p.eval (x + δ) := by rw [← eval_invBranch P k hy]; exact hmono hx hxR (by linarith)
    let η := min (y - P.p.eval (x - δ)) (P.p.eval (x + δ) - y)
    refine ⟨η, lt_min (by linarith) (by linarith), fun z hz hzy => ?_⟩
    rw [Real.dist_eq] at hzy ⊢
    have hz1 : P.p.eval (x - δ) < z := by linarith [(abs_lt.mp hzy).1, min_le_left (y - P.p.eval (x - δ)) (P.p.eval (x + δ) - y)]
    have hz2 : z < P.p.eval (x + δ) := by linarith [(abs_lt.mp hzy).2, min_le_right (y - P.p.eval (x - δ)) (P.p.eval (x + δ) - y)]
    have htz := invBranch_mem P k hz
    have htz_eval := eval_invBranch P k hz
    have h1 : x - δ < invBranch P k z := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq] at htz_eval; linarith
      · have := hmono htz hxL hlt; linarith
    have h2 : invBranch P k z < x + δ := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [← heq] at htz_eval; linarith
      · have := hmono hxR htz hlt; linarith
    rw [abs_lt]
    exact ⟨by linarith [min_le_right (δ0 / 2) (ε / 2)], by linarith [min_le_right (δ0 / 2) (ε / 2)]⟩
  · have hanti := (P.branch_monotonicity k).2 hodd
    have hlt1 : y < P.p.eval (x - δ) := by rw [← eval_invBranch P k hy]; exact hanti hxL hx (by linarith)
    have hlt2 : P.p.eval (x + δ) < y := by rw [← eval_invBranch P k hy]; exact hanti hx hxR (by linarith)
    let η := min (P.p.eval (x - δ) - y) (y - P.p.eval (x + δ))
    refine ⟨η, lt_min (by linarith) (by linarith), fun z hz hzy => ?_⟩
    rw [Real.dist_eq] at hzy ⊢
    have hz1 : P.p.eval (x + δ) < z := by linarith [(abs_lt.mp hzy).1, min_le_right (P.p.eval (x - δ) - y) (y - P.p.eval (x + δ))]
    have hz2 : z < P.p.eval (x - δ) := by linarith [(abs_lt.mp hzy).2, min_le_left (P.p.eval (x - δ) - y) (y - P.p.eval (x + δ))]
    have htz := invBranch_mem P k hz
    have htz_eval := eval_invBranch P k hz
    have h1 : x - δ < invBranch P k z := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq] at htz_eval; linarith
      · have := hanti htz hxL hlt; linarith
    have h2 : invBranch P k z < x + δ := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [← heq] at htz_eval; linarith
      · have := hanti hxR htz hlt; linarith
    rw [abs_lt]
    exact ⟨by linarith [min_le_right (δ0 / 2) (ε / 2)], by linarith [min_le_right (δ0 / 2) (ε / 2)]⟩

/-- Every value in openRange P k belongs to (P.closedRange k).toSet. -/
lemma openRange_subset_closedRange (P : OddPosLeadPoly) (k : Fin (P.numExtr + 1)) :
    openRange P k ⊆ (P.closedRange k).toSet := by
  rintro _ ⟨x, hx, rfl⟩
  have hle_right : ∀ (h1 : k.1 < P.numExtr),
      (Even k.1 → P.p.eval x ≤ P.p.eval (P.extrPt ⟨k.1, h1⟩)) ∧
      (Odd k.1 → P.p.eval (P.extrPt ⟨k.1, h1⟩) ≤ P.p.eval x) := by
    intro h1
    let b := P.extrPt ⟨k.1, h1⟩
    have hxb : x < b := by
      unfold OddPosLeadPoly.openInterval at hx; dsimp only at hx
      have := hx.2; rw [dite_eq_left h1, EReal.coe_lt_coe_iff] at this; exact this
    have hcont : Tendsto P.p.eval (𝓝[<] b) (𝓝 (P.p.eval b)) :=
      P.p.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    constructor
    · intro hev
      have hmono := (P.branch_monotonicity k).1 hev
      have hev_f : ∀ᶠ t in 𝓝[<] b, P.p.eval x ≤ P.p.eval t := by
        filter_upwards [Ioo_mem_nhdsLT hxb] with t ht
        have ht_in : t ∈ P.openInterval k := by
          unfold OddPosLeadPoly.openInterval at hx ⊢; dsimp only at hx ⊢
          rw [dite_eq_left h1]
          exact ⟨lt_trans hx.1 (EReal.coe_lt_coe_iff.mpr ht.1), EReal.coe_lt_coe_iff.mpr ht.2⟩
        exact le_of_lt (hmono hx ht_in ht.1)
      exact ge_of_tendsto hcont hev_f
    · intro hodd
      have hanti := (P.branch_monotonicity k).2 hodd
      have hev_f : ∀ᶠ t in 𝓝[<] b, P.p.eval t ≤ P.p.eval x := by
        filter_upwards [Ioo_mem_nhdsLT hxb] with t ht
        have ht_in : t ∈ P.openInterval k := by
          unfold OddPosLeadPoly.openInterval at hx ⊢; dsimp only at hx ⊢
          rw [dite_eq_left h1]
          exact ⟨lt_trans hx.1 (EReal.coe_lt_coe_iff.mpr ht.1), EReal.coe_lt_coe_iff.mpr ht.2⟩
        exact le_of_lt (hanti hx ht_in ht.1)
      exact le_of_tendsto hcont hev_f
  have hle_left : ∀ (h0 : 0 < k.1),
      (Even k.1 → P.p.eval (P.extrPt ⟨k.1 - 1, by have := k.2; omega⟩) ≤ P.p.eval x) ∧
      (Odd k.1 → P.p.eval x ≤ P.p.eval (P.extrPt ⟨k.1 - 1, by have := k.2; omega⟩)) := by
    intro h0
    let a := P.extrPt ⟨k.1 - 1, by have := k.2; omega⟩
    have hax : a < x := by
      unfold OddPosLeadPoly.openInterval at hx; dsimp only at hx
      have := hx.1; rw [dite_eq_left h0, EReal.coe_lt_coe_iff] at this; exact this
    have hcont : Tendsto P.p.eval (𝓝[>] a) (𝓝 (P.p.eval a)) :=
      P.p.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    constructor
    · intro hev
      have hmono := (P.branch_monotonicity k).1 hev
      have hev_f : ∀ᶠ t in 𝓝[>] a, P.p.eval t ≤ P.p.eval x := by
        filter_upwards [Ioo_mem_nhdsGT hax] with t ht
        have ht_in : t ∈ P.openInterval k := by
          unfold OddPosLeadPoly.openInterval at hx ⊢; dsimp only at hx ⊢
          rw [dite_eq_left h0]
          exact ⟨EReal.coe_lt_coe_iff.mpr ht.1, lt_trans (EReal.coe_lt_coe_iff.mpr ht.2) hx.2⟩
        exact le_of_lt (hmono ht_in hx ht.2)
      exact le_of_tendsto hcont hev_f
    · intro hodd
      have hanti := (P.branch_monotonicity k).2 hodd
      have hev_f : ∀ᶠ t in 𝓝[>] a, P.p.eval x ≤ P.p.eval t := by
        filter_upwards [Ioo_mem_nhdsGT hax] with t ht
        have ht_in : t ∈ P.openInterval k := by
          unfold OddPosLeadPoly.openInterval at hx ⊢; dsimp only at hx ⊢
          rw [dite_eq_left h0]
          exact ⟨EReal.coe_lt_coe_iff.mpr ht.1, lt_trans (EReal.coe_lt_coe_iff.mpr ht.2) hx.2⟩
        exact le_of_lt (hanti ht_in hx ht.2)
      exact ge_of_tendsto hcont hev_f
  unfold OddPosLeadPoly.closedRange ClosedInterval.toSet
  simp only [Set.mem_ofPred_eq]
  by_cases hk0 : k.1 = 0
  · rw [dite_eq_left hk0]
    by_cases h1 : 0 < P.numExtr
    · rw [dite_eq_left h1]; dsimp only
      refine ⟨bot_le, EReal.coe_le_coe_iff.mpr ?_⟩
      have h1' : k.1 < P.numExtr := by omega
      have h := (hle_right h1').1 ⟨0, by omega⟩
      have hidx : (⟨k.1, h1'⟩ : Fin P.numExtr) = ⟨0, h1⟩ := Fin.ext hk0
      rwa [hidx] at h
    · rw [dite_eq_right h1]; exact ⟨bot_le, le_top⟩
  · rw [dite_eq_right hk0]
    by_cases h1 : k.1 < P.numExtr
    · rw [dite_eq_left h1]; dsimp only
      let yL := P.p.eval (P.extrPt ⟨k.1 - 1, by have := k.2; omega⟩)
      let yR := P.p.eval (P.extrPt ⟨k.1, h1⟩)
      rcases Nat.even_or_odd k.1 with hev | hodd
      · have hL := (hle_left (by omega)).1 hev
        have hR := (hle_right h1).1 hev
        exact ⟨(min_le_left (yL : EReal) (yR : EReal)).trans (EReal.coe_le_coe_iff.mpr hL),
          (EReal.coe_le_coe_iff.mpr hR).trans (le_max_right (yL : EReal) (yR : EReal))⟩
      · have hL := (hle_left (by omega)).2 hodd
        have hR := (hle_right h1).2 hodd
        exact ⟨(min_le_right (yL : EReal) (yR : EReal)).trans (EReal.coe_le_coe_iff.mpr hR),
          (EReal.coe_le_coe_iff.mpr hL).trans (le_max_left (yL : EReal) (yR : EReal))⟩
    · rw [dite_eq_right h1]; dsimp only
      have hk_eq : k.1 = P.numExtr := by have := k.2; omega
      have hev : Even k.1 := by rw [hk_eq]; exact P.even_numExtr
      have hL := (hle_left (by omega)).1 hev
      have hidx : (⟨k.1 - 1, by have := k.2; omega⟩ : Fin P.numExtr) = ⟨P.numExtr - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at hL
      exact ⟨EReal.coe_le_coe_iff.mpr hL, le_top⟩

/-! ### The Spectral Open-Locus Condition and Lemma 1 -/

/-- Spectral characterization of the open locus of matPoly P (§1 Lemma 1):
(1) no eigenvalue of A is a local extremum of P.p, and
(2) distinct eigenvalues of A have distinct images under P.p. -/
def IsSpectralOpen (P : OddPosLeadPoly) (A : HermitianMat 𝕜 n) : Prop :=
  (∀ i : Fin n, ¬ IsLocalExtr P.p.eval (HermitianMat.sortedEig A i)) ∧
  (∀ i j : Fin n, HermitianMat.sortedEig A i ≠ HermitianMat.sortedEig A j →
    P.p.eval (HermitianMat.sortedEig A i) ≠ P.p.eval (HermitianMat.sortedEig A j))

/-- The spectral open-locus set { A | IsSpectralOpen P A } is open in HermitianMat 𝕜 n. -/
theorem isOpen_isSpectralOpen (P : OddPosLeadPoly) :
    IsOpen { A : HermitianMat 𝕜 n | IsSpectralOpen P A } := by
  rw [Metric.isOpen_iff]
  intro A ⟨hnoExtr, hnoColl⟩
  have hw_ex : ∀ i : Fin n, ∃ k : Fin (P.numExtr + 1), HermitianMat.sortedEig A i ∈ P.openInterval k :=
    fun i => (P.mem_openInterval_of_not_localExtr (hnoExtr i)).exists
  choose w hw using hw_ex
  have hev : ∀ᶠ B in 𝓝 A, IsSpectralOpen P B := by
    have h1 : ∀ i : Fin n, ∀ᶠ B in 𝓝 A, HermitianMat.sortedEig B i ∈ P.openInterval (w i) :=
      fun i => (HermitianMat.continuous_sortedEig i).continuousAt.eventually
        ((P.isOpen_openInterval (w i)).mem_nhds (hw i))
    have h2 : ∀ i j : Fin n, ∀ᶠ B in 𝓝 A,
        HermitianMat.sortedEig B i ≠ HermitianMat.sortedEig B j →
          P.p.eval (HermitianMat.sortedEig B i) ≠ P.p.eval (HermitianMat.sortedEig B j) := by
      intro i j
      by_cases hij : HermitianMat.sortedEig A i = HermitianMat.sortedEig A j
      · have hw_eq : w i = w j :=
          (P.mem_openInterval_of_not_localExtr (hnoExtr i)).unique (hw i) (hij ▸ hw j)
        filter_upwards [h1 i, h1 j] with B hBi hBj hne heq
        rw [hw_eq] at hBi
        exact hne (injOn_openInterval P (w j) hBi hBj heq)
      · have hpeq : P.p.eval (HermitianMat.sortedEig A i) ≠ P.p.eval (HermitianMat.sortedEig A j) :=
          hnoColl i j hij
        have hcont : Continuous (fun B : HermitianMat 𝕜 n =>
            (P.p.eval (HermitianMat.sortedEig B i), P.p.eval (HermitianMat.sortedEig B j))) :=
          (P.p.continuous.comp (HermitianMat.continuous_sortedEig i)).prodMk
            (P.p.continuous.comp (HermitianMat.continuous_sortedEig j))
        have hopen : IsOpen { q : ℝ × ℝ | q.1 ≠ q.2 } := isClosed_diagonal.isOpen_compl
        filter_upwards [hcont.continuousAt.eventually (hopen.mem_nhds hpeq)] with B hB _
        exact hB
    filter_upwards [Filter.eventually_all.mpr h1,
      Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (h2 i))] with B hB1 hB2
    exact ⟨fun i => P.no_localExtr_in_openInterval (w i) (hB1 i), fun i j => hB2 i j⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  exact ⟨ε, hε, fun B hB => hball hB⟩

/-- Helper: matPoly P X applied to sortedBasis X m is p(sortedEig X m) • sortedBasis X m. -/
lemma toEuclideanLin_matPoly_sortedBasis (P : OddPosLeadPoly) (X : HermitianMat 𝕜 n) (m : Fin n) :
    (matPoly P X).1.toEuclideanLin (HermitianMat.sortedBasis X m) =
      ((P.p.eval (HermitianMat.sortedEig X m) : ℝ) : 𝕜) • HermitianMat.sortedBasis X m := by
  have hspec := HermitianMat.spectral_eq_conj_sortedDiag X
  have hXeq : matPoly P X =
      (HermitianMat.diag (fun j => P.p.eval (HermitianMat.sortedEig X j))).conj
        (HermitianMat.sortedUnitary X) := by
    conv_lhs => rw [hspec]
    rw [matPoly_conj, matPoly_diag]
  have hU : (HermitianMat.sortedUnitary X).1.toEuclideanLin (EuclideanSpace.basisFun (Fin n) 𝕜 m) =
      HermitianMat.sortedBasis X m := by
    ext j
    simp [HermitianMat.sortedUnitary, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      EuclideanSpace.basisFun_apply, Module.Basis.toMatrix_apply]
  have hUstar : (HermitianMat.sortedUnitary X).1ᴴ.toEuclideanLin (HermitianMat.sortedBasis X m) =
      EuclideanSpace.basisFun (Fin n) 𝕜 m := by
    have hmul : (HermitianMat.sortedUnitary X).1ᴴ * (HermitianMat.sortedUnitary X).1 = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (HermitianMat.sortedUnitary X).2
    rw [← hU]
    have hact : ((HermitianMat.sortedUnitary X).1ᴴ).toEuclideanLin
        ((HermitianMat.sortedUnitary X).1.toEuclideanLin (EuclideanSpace.basisFun (Fin n) 𝕜 m)) =
        (((HermitianMat.sortedUnitary X).1ᴴ * (HermitianMat.sortedUnitary X).1).toEuclideanLin)
          (EuclideanSpace.basisFun (Fin n) 𝕜 m) := by
      ext j; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [hact, hmul]; simp
  have hdiag : (Matrix.diagonal (fun j => ((P.p.eval (HermitianMat.sortedEig X j) : ℝ) : 𝕜))).toEuclideanLin
      (EuclideanSpace.basisFun (Fin n) 𝕜 m) =
      ((P.p.eval (HermitianMat.sortedEig X m) : ℝ) : 𝕜) • EuclideanSpace.basisFun (Fin n) 𝕜 m := by
    ext j
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.toLp_apply,
      Matrix.mulVec_diagonal, EuclideanSpace.basisFun_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hjm : j = m
    · subst hjm; simp
    · simp [hjm]
  rw [hXeq]
  change ((HermitianMat.sortedUnitary X).1 *
    Matrix.diagonal (fun j => ((P.p.eval (HermitianMat.sortedEig X j) : ℝ) : 𝕜)) *
    (HermitianMat.sortedUnitary X).1ᴴ).toEuclideanLin (HermitianMat.sortedBasis X m) = _
  have hact : ((HermitianMat.sortedUnitary X).1 *
      Matrix.diagonal (fun j => ((P.p.eval (HermitianMat.sortedEig X j) : ℝ) : 𝕜)) *
      (HermitianMat.sortedUnitary X).1ᴴ).toEuclideanLin (HermitianMat.sortedBasis X m) =
    (HermitianMat.sortedUnitary X).1.toEuclideanLin
      ((Matrix.diagonal (fun j => ((P.p.eval (HermitianMat.sortedEig X j) : ℝ) : 𝕜))).toEuclideanLin
        ((HermitianMat.sortedUnitary X).1ᴴ.toEuclideanLin (HermitianMat.sortedBasis X m))) := by
    ext j; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hact, hUstar, hdiag, map_smul, hU]

/-- Every eigenvalue of matPoly P A is P.p.eval (sortedEig A k) for some k. -/
lemma sortedEig_matPoly_mem (P : OddPosLeadPoly) (A : HermitianMat 𝕜 n) (i : Fin n) :
    ∃ k : Fin n, HermitianMat.sortedEig (matPoly P A) i = P.p.eval (HermitianMat.sortedEig A k) := by
  let Y := matPoly P A
  let y := HermitianMat.sortedEig Y i
  let v := HermitianMat.sortedBasis Y i
  have hv_ne : v ≠ 0 := (HermitianMat.sortedBasis Y).orthonormal.ne_zero i
  have hYv : Y.1.toEuclideanLin v = (y : 𝕜) • v := HermitianMat.toEuclideanLin_sortedBasis Y i
  let b := HermitianMat.sortedBasis A
  have hex : ∃ k : Fin n, ⟪b k, v⟫_𝕜 ≠ 0 := by
    by_contra hall; push Not at hall
    exact hv_ne (by rw [← b.sum_repr' v]; simp [hall])
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, ?_⟩
  have hYbk := toEuclideanLin_matPoly_sortedBasis P A k
  have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr Y.2) (b k) v
  rw [hYbk, hYv, inner_smul_left, inner_smul_right] at hsym
  simp only [RCLike.conj_ofReal] at hsym
  exact (RCLike.ofReal_injective (mul_right_cancel₀ hk hsym)).symm

/-- Lemma 1 (Sufficiency): { A | IsSpectralOpen P A } ⊆ robustLocus (matPoly P). -/
theorem isSpectralOpen_subset_robustLocus (P : OddPosLeadPoly) :
    { A : HermitianMat 𝕜 n | IsSpectralOpen P A } ⊆ robustLocus (matPoly (𝕜 := 𝕜) (n := n) P) := by
  refine interior_maximal ?_ (isOpen_isSpectralOpen P)
  intro A ⟨hnoExtr, hnoColl⟩ U hU
  have hrange : closure (Set.range (matPoly (𝕜 := 𝕜) (n := n) P)) = Set.univ := by
    rw [Set.range_eq_univ.mpr (surjective_matPoly P), closure_univ]
  change (matPoly P) '' U ∈ nhdsWithin (matPoly P A) (closure (Set.range (matPoly P)))
  rw [hrange, nhdsWithin_univ]
  let Y := matPoly P A
  have hπ_ex : ∀ i : Fin n, ∃ k : Fin n, HermitianMat.sortedEig Y i = P.p.eval (HermitianMat.sortedEig A k) :=
    fun i => sortedEig_matPoly_mem P A i
  choose π hπ using hπ_ex
  have hw_ex : ∀ i : Fin n, ∃ k : Fin (P.numExtr + 1),
      HermitianMat.sortedEig A (π i) ∈ P.openInterval k :=
    fun i => (P.mem_openInterval_of_not_localExtr (hnoExtr (π i))).exists
  choose w hw using hw_ex
  let g : HermitianMat 𝕜 n → HermitianMat 𝕜 n := fun Y' =>
    (HermitianMat.diag (fun i => invBranch P (w i) (HermitianMat.sortedEig Y' i))).conj
      (HermitianMat.sortedUnitary Y')
  have hright_inv : ∀ᶠ Y' in 𝓝 Y, matPoly P (g Y') = Y' := by
    have hall : ∀ᶠ Y' in 𝓝 Y, ∀ i : Fin n, HermitianMat.sortedEig Y' i ∈ openRange P (w i) := by
      refine Filter.eventually_all.mpr fun i => ?_
      have hyi : HermitianMat.sortedEig Y i ∈ openRange P (w i) :=
        ⟨HermitianMat.sortedEig A (π i), hw i, (hπ i).symm⟩
      exact (HermitianMat.continuous_sortedEig i).continuousAt.eventually
        ((isOpen_openRange P (w i)).mem_nhds hyi)
    filter_upwards [hall] with Y' hY'
    simp only [g, matPoly_conj, matPoly_diag]
    have hdiag : HermitianMat.diag (𝕜 := 𝕜)
        (fun i => P.p.eval (invBranch P (w i) (HermitianMat.sortedEig Y' i))) =
        HermitianMat.diag (HermitianMat.sortedEig Y') := by
      congr 1; funext i; exact eval_invBranch P (w i) (hY' i)
    rw [hdiag, ← HermitianMat.spectral_eq_conj_sortedDiag Y']
  classical
  let specY : Finset ℝ := Finset.univ.image (HermitianMat.sortedEig Y)
  let valOf : ℝ → ℝ := fun y =>
    if h : ∃ i : Fin n, HermitianMat.sortedEig Y i = y
    then HermitianMat.sortedEig A (π (Classical.choose h))
    else 0
  have hvalOf : ∀ i : Fin n, valOf (HermitianMat.sortedEig Y i) = HermitianMat.sortedEig A (π i) := by
    intro i
    have hex : ∃ j : Fin n, HermitianMat.sortedEig Y j = HermitianMat.sortedEig Y i := ⟨i, rfl⟩
    unfold valOf
    rw [dite_eq_left hex]
    let j := Classical.choose hex
    have hj : HermitianMat.sortedEig Y j = HermitianMat.sortedEig Y i := Classical.choose_spec hex
    by_contra hne
    exact hnoColl (π j) (π i) hne (by rw [← hπ j, ← hπ i, hj])
  let q : ℝ[X] := Lagrange.interpolate specY id valOf
  have hq_eval : ∀ i : Fin n, q.eval (HermitianMat.sortedEig Y i) = HermitianMat.sortedEig A (π i) := by
    intro i
    have hmem : HermitianMat.sortedEig Y i ∈ specY :=
      Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hinj : Set.InjOn (id : ℝ → ℝ) (specY : Set ℝ) := fun _ _ _ _ h => h
    dsimp only [q]
    have h1 := Lagrange.eval_interpolate_at_node valOf hinj hmem
    simpa [hvalOf i] using h1
  have hq_on_A : ∀ k : Fin n, q.eval (P.p.eval (HermitianMat.sortedEig A k)) =
      HermitianMat.sortedEig A k := by
    intro k
    have hex : ∃ i : Fin n, HermitianMat.sortedEig Y i = P.p.eval (HermitianMat.sortedEig A k) := by
      let bA := HermitianMat.sortedBasis A
      let bY := HermitianMat.sortedBasis Y
      have hne0 : bA k ≠ 0 := bA.orthonormal.ne_zero k
      have hex_i : ∃ i : Fin n, ⟪bY i, bA k⟫_𝕜 ≠ 0 := by
        by_contra hall; push Not at hall
        exact hne0 (by rw [← bY.sum_repr' (bA k)]; simp [hall])
      obtain ⟨i, hi⟩ := hex_i
      refine ⟨i, ?_⟩
      have hYbi := HermitianMat.toEuclideanLin_sortedBasis Y i
      have hYbk := toEuclideanLin_matPoly_sortedBasis P A k
      have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr Y.2) (bY i) (bA k)
      rw [hYbi, hYbk, inner_smul_left, inner_smul_right] at hsym
      simp only [RCLike.conj_ofReal] at hsym
      exact RCLike.ofReal_injective (mul_right_cancel₀ hi hsym)
    obtain ⟨i, hi⟩ := hex
    rw [← hi, hq_eval i]
    by_contra hne
    exact hnoColl (π i) k hne (by rw [← hπ i, hi])
  let qMat : HermitianMat 𝕜 n → Matrix (Fin n) (Fin n) 𝕜 :=
    fun Y' => Polynomial.aeval Y'.1 (q.map (algebraMap ℝ 𝕜))
  have hqMat_conj : ∀ (U : Matrix.unitaryGroup (Fin n) 𝕜) (d : Fin n → ℝ),
      qMat ((HermitianMat.diag d).conj U) =
        ((HermitianMat.diag (fun i => q.eval (d i))).conj U).1 := by
    intro U d
    have hmul : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
    have hmul2 : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
    have hpow : ∀ m : ℕ, (U.1 * Matrix.diagonal (fun i => (d i : 𝕜)) * U.1ᴴ) ^ m =
        U.1 * Matrix.diagonal (fun i => ((d i ^ m : ℝ) : 𝕜)) * U.1ᴴ := by
      intro m
      induction m with
      | zero =>
        simp only [pow_zero, RCLike.ofReal_one, Matrix.diagonal_one, Matrix.mul_one, hmul2]
      | succ m ih =>
        rw [pow_succ, ih]
        calc U.1 * Matrix.diagonal (fun i => ((d i ^ m : ℝ) : 𝕜)) * U.1ᴴ *
              (U.1 * Matrix.diagonal (fun i => (d i : 𝕜)) * U.1ᴴ)
            = U.1 * Matrix.diagonal (fun i => ((d i ^ m : ℝ) : 𝕜)) * (U.1ᴴ * U.1) *
                Matrix.diagonal (fun i => (d i : 𝕜)) * U.1ᴴ := by simp [Matrix.mul_assoc]
          _ = U.1 * (Matrix.diagonal (fun i => ((d i ^ m : ℝ) : 𝕜)) *
                Matrix.diagonal (fun i => (d i : 𝕜))) * U.1ᴴ := by
              rw [hmul, Matrix.mul_one]; simp [Matrix.mul_assoc]
          _ = U.1 * Matrix.diagonal (fun i => ((d i ^ (m + 1) : ℝ) : 𝕜)) * U.1ᴴ := by
              congr 2; rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; simp [pow_succ]
    have hgen : ∀ r : ℝ[X], Polynomial.aeval (U.1 * Matrix.diagonal (fun i => (d i : 𝕜)) * U.1ᴴ)
        (r.map (algebraMap ℝ 𝕜)) =
        U.1 * Matrix.diagonal (fun i => ((r.eval (d i) : ℝ) : 𝕜)) * U.1ᴴ := by
      intro r
      induction r using Polynomial.induction_on' with
      | add p1 p2 ih1 ih2 =>
        rw [Polynomial.map_add, map_add, ih1, ih2]
        have hdiag_add : Matrix.diagonal (fun i => ((p1.eval (d i) : ℝ) : 𝕜)) +
            Matrix.diagonal (fun i => ((p2.eval (d i) : ℝ) : 𝕜)) =
            Matrix.diagonal (fun i => (((p1 + p2).eval (d i) : ℝ) : 𝕜)) := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [← Matrix.add_mul, ← Matrix.mul_add, hdiag_add]
      | monomial m c =>
        rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
          smul_mul_assoc, one_mul, hpow m, ← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 2
        ext i j; by_cases hij : i = j <;> simp [hij, Polynomial.eval_monomial]
    exact hgen q
  have hqMat_Y : qMat Y = A.1 := by
    have hYeq : Y = (HermitianMat.diag (fun j => P.p.eval (HermitianMat.sortedEig A j))).conj
        (HermitianMat.sortedUnitary A) := by
      conv_lhs => rw [show Y = matPoly P A from rfl, HermitianMat.spectral_eq_conj_sortedDiag A]
      rw [matPoly_conj, matPoly_diag]
    rw [hYeq, hqMat_conj]
    have hdiag : HermitianMat.diag (𝕜 := 𝕜) (fun i => q.eval (P.p.eval (HermitianMat.sortedEig A i))) =
        HermitianMat.diag (HermitianMat.sortedEig A) := by
      congr 1; funext i; exact hq_on_A i
    rw [hdiag]
    exact congrArg Subtype.val (HermitianMat.spectral_eq_conj_sortedDiag A).symm
  have hqMat_cont : Continuous qMat := by
    have hgen : ∀ r : ℝ[X], Continuous (fun M : Matrix (Fin n) (Fin n) 𝕜 =>
        Polynomial.aeval M (r.map (algebraMap ℝ 𝕜))) := by
      intro r
      induction r using Polynomial.induction_on' with
      | add p1 p2 ih1 ih2 =>
        have : (fun M : Matrix (Fin n) (Fin n) 𝕜 =>
            Polynomial.aeval M ((p1 + p2).map (algebraMap ℝ 𝕜))) =
            fun M => Polynomial.aeval M (p1.map (algebraMap ℝ 𝕜)) +
              Polynomial.aeval M (p2.map (algebraMap ℝ 𝕜)) := by
          ext M; rw [Polynomial.map_add, map_add]
        rw [this]; exact ih1.add ih2
      | monomial m c =>
        have : (fun M : Matrix (Fin n) (Fin n) 𝕜 =>
            Polynomial.aeval M ((Polynomial.monomial m c).map (algebraMap ℝ 𝕜))) =
            fun M => ((c : 𝕜) • (M ^ m)) := by
          ext M
          rw [Polynomial.map_monomial, Polynomial.aeval_monomial,
            Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        rw [this]; exact (continuous_pow m).const_smul (c : 𝕜)
    exact (hgen q).comp continuous_subtypeVal
  have hg_tendsto : Tendsto g (𝓝 Y) (𝓝 A) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 : ∀ᶠ Y' in 𝓝 Y, ‖qMat Y' - A.1‖ < ε / 2 := by
      have hcont : Tendsto (fun Y' => ‖qMat Y' - A.1‖) (𝓝 Y) (𝓝 ‖qMat Y - A.1‖) :=
        (hqMat_cont.sub continuous_const).norm.continuousAt
      rw [hqMat_Y, sub_self, norm_zero] at hcont
      exact hcont.eventually (Iio_mem_nhds (half_pos hε))
    have h2 : ∀ᶠ Y' in 𝓝 Y, ∀ i : Fin n,
        |invBranch P (w i) (HermitianMat.sortedEig Y' i) - q.eval (HermitianMat.sortedEig Y' i)| ≤ ε / 3 := by
      refine Filter.eventually_all.mpr fun i => ?_
      have hyi : HermitianMat.sortedEig Y i ∈ openRange P (w i) :=
        ⟨HermitianMat.sortedEig A (π i), hw i, (hπ i).symm⟩
      have hcont_inv : ContinuousAt (fun Y' : HermitianMat 𝕜 n =>
          invBranch P (w i) (HermitianMat.sortedEig Y' i)) Y := by
        have h1 : ContinuousAt (invBranch P (w i)) (HermitianMat.sortedEig Y i) :=
          (continuousOn_invBranch P (w i)).continuousAt ((isOpen_openRange P (w i)).mem_nhds hyi)
        have h2 : ContinuousAt (fun Y' : HermitianMat 𝕜 n => HermitianMat.sortedEig Y' i) Y :=
          (HermitianMat.continuous_sortedEig i).continuousAt
        exact ContinuousAt.comp (f := fun Y' : HermitianMat 𝕜 n => HermitianMat.sortedEig Y' i) h1 h2
      have hcont_q : ContinuousAt (fun Y' : HermitianMat 𝕜 n =>
          q.eval (HermitianMat.sortedEig Y' i)) Y :=
        q.continuous.continuousAt.comp (HermitianMat.continuous_sortedEig i).continuousAt
      have hdiff_cont : ContinuousAt (fun Y' : HermitianMat 𝕜 n =>
          |invBranch P (w i) (HermitianMat.sortedEig Y' i) - q.eval (HermitianMat.sortedEig Y' i)|) Y :=
        (hcont_inv.sub hcont_q).abs
      have hval0 : |invBranch P (w i) (HermitianMat.sortedEig Y i) - q.eval (HermitianMat.sortedEig Y i)| = 0 := by
        rw [hπ i, invBranch_eval P (w i) (hw i), ← hπ i, hq_eval i, sub_self, abs_zero]
      have hlt : ∀ᶠ Y' in 𝓝 Y,
          |invBranch P (w i) (HermitianMat.sortedEig Y' i) - q.eval (HermitianMat.sortedEig Y' i)| < ε / 3 :=
        hdiff_cont.eventually (Iio_mem_nhds (by dsimp only; rw [hval0]; linarith))
      exact hlt.mono fun _ h => le_of_lt h
    filter_upwards [h1, h2] with Y' hY'1 hY'2
    rw [Subtype.dist_eq, dist_eq_norm]
    have hdiff_norm : ‖(g Y').1 - qMat Y'‖ ≤ ε / 3 := by
      have hqY' : qMat Y' = ((HermitianMat.diag (fun i => q.eval (HermitianMat.sortedEig Y' i))).conj
          (HermitianMat.sortedUnitary Y')).1 := by
        conv_lhs => rw [HermitianMat.spectral_eq_conj_sortedDiag Y']
        exact hqMat_conj (HermitianMat.sortedUnitary Y') (HermitianMat.sortedEig Y')
      rw [hqY']
      let dDiff : Fin n → ℝ := fun i =>
        invBranch P (w i) (HermitianMat.sortedEig Y' i) - q.eval (HermitianMat.sortedEig Y' i)
      have hsub_eq : (g Y').1 - ((HermitianMat.diag (fun i => q.eval (HermitianMat.sortedEig Y' i))).conj
          (HermitianMat.sortedUnitary Y')).1 =
          ((HermitianMat.diag dDiff).conj (HermitianMat.sortedUnitary Y')).1 := by
        simp only [g, HermitianMat.conj, HermitianMat.diag]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2
        ext i j; by_cases hij : i = j <;> simp [hij, dDiff]
      rw [hsub_eq, HermitianMat.opNorm_conj, HermitianMat.opNorm_le_iff _ (by linarith)]
      intro i
      have heig_mem : ∃ k : Fin n, HermitianMat.sortedEig (HermitianMat.diag (𝕜 := 𝕜) dDiff) i = dDiff k := by
        let D : HermitianMat 𝕜 n := HermitianMat.diag dDiff
        let v := HermitianMat.sortedBasis D i
        have hv_ne : v ≠ 0 := (HermitianMat.sortedBasis D).orthonormal.ne_zero i
        let e := EuclideanSpace.basisFun (Fin n) 𝕜
        have hex : ∃ k : Fin n, ⟪e k, v⟫_𝕜 ≠ 0 := by
          by_contra hall; push Not at hall
          exact hv_ne (by rw [← e.sum_repr' v]; simp [hall])
        obtain ⟨k, hk⟩ := hex
        refine ⟨k, ?_⟩
        have hDv := HermitianMat.toEuclideanLin_sortedBasis D i
        have hDek : D.1.toEuclideanLin (e k) = (dDiff k : 𝕜) • e k := by
          ext j
          simp only [D, HermitianMat.diag, e, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
            PiLp.toLp_apply, Matrix.mulVec_diagonal, EuclideanSpace.basisFun_apply,
            PiLp.smul_apply, smul_eq_mul]
          by_cases hjk : j = k
          · subst hjk; simp
          · simp [hjk]
        have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr D.2) (e k) v
        rw [hDek, hDv, inner_smul_left, inner_smul_right] at hsym
        simp only [RCLike.conj_ofReal] at hsym
        exact (RCLike.ofReal_injective (mul_right_cancel₀ hk hsym)).symm
      obtain ⟨k, hk⟩ := heig_mem
      rw [hk]
      exact hY'2 k
    calc ‖(g Y').1 - A.1‖
        = ‖((g Y').1 - qMat Y') + (qMat Y' - A.1)‖ := by abel_nf
      _ ≤ ‖(g Y').1 - qMat Y'‖ + ‖qMat Y' - A.1‖ := norm_add_le _ _
      _ < ε := by linarith
  have hmem_U : ∀ᶠ Y' in 𝓝 Y, g Y' ∈ U := hg_tendsto.eventually hU
  exact Filter.mem_of_superset (hmem_U.and hright_inv) fun Y' ⟨hgU, hpg⟩ => ⟨g Y', hgU, hpg⟩

/-- Necessity (part 1): if A ∈ openLocus (matPoly P), then distinct eigenvalues of A have
distinct images under P.p (no collision). -/
lemma no_collision_of_mem_openLocus (P : OddPosLeadPoly) {A : HermitianMat 𝕜 n}
    (hA : A ∈ openLocus (matPoly (𝕜 := 𝕜) (n := n) P)) :
    ∀ i j : Fin n, HermitianMat.sortedEig A i ≠ HermitianMat.sortedEig A j →
      P.p.eval (HermitianMat.sortedEig A i) ≠ P.p.eval (HermitianMat.sortedEig A j) := by
  intro i j hne heq
  let lam := HermitianMat.sortedEig A
  let y := P.p.eval (lam i)
  let U := HermitianMat.sortedUnitary A
  let B0_mat : Matrix (Fin n) (Fin n) 𝕜 :=
    Matrix.of fun a b => if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then 1 else 0
  have hB0_herm : B0_mat.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext a b
    simp only [Matrix.conjTranspose_apply, B0_mat, Matrix.of_apply]
    have hiff : ((b = i ∧ a = j) ∨ (b = j ∧ a = i)) ↔ ((a = i ∧ b = j) ∨ (a = j ∧ b = i)) := by
      tauto
    by_cases h1 : (b = i ∧ a = j) ∨ (b = j ∧ a = i)
    · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]; simp
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hiff.mpr h))]; simp
  let B0 : HermitianMat 𝕜 n := ⟨B0_mat, hB0_herm⟩
  let B : HermitianMat 𝕜 n := HermitianMat.conj U B0
  have hnot_comm : A.1 * B.1 ≠ B.1 * A.1 := by
    intro hcomm
    have hmul : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
    have hspec : A.1 = U.1 * Matrix.diagonal (fun k => (lam k : 𝕜)) * U.1ᴴ :=
      congrArg Subtype.val (HermitianMat.spectral_eq_conj_sortedDiag A)
    have hconj_comm : Matrix.diagonal (fun k => (lam k : 𝕜)) * B0_mat =
        B0_mat * Matrix.diagonal (fun k => (lam k : 𝕜)) := by
      have h1 : U.1ᴴ * (A.1 * B.1) * U.1 = U.1ᴴ * (B.1 * A.1) * U.1 := by rw [hcomm]
      have hL : U.1ᴴ * (A.1 * B.1) * U.1 = Matrix.diagonal (fun k => (lam k : 𝕜)) * B0_mat := by
        rw [hspec]; change U.1ᴴ * (U.1 * Matrix.diagonal (fun k => (lam k : 𝕜)) * U.1ᴴ * (U.1 * B0_mat * U.1ᴴ)) * U.1 = _
        calc U.1ᴴ * (U.1 * Matrix.diagonal (fun k => (lam k : 𝕜)) * U.1ᴴ * (U.1 * B0_mat * U.1ᴴ)) * U.1
            = (U.1ᴴ * U.1) * Matrix.diagonal (fun k => (lam k : 𝕜)) * (U.1ᴴ * U.1) * B0_mat * (U.1ᴴ * U.1) := by
              simp [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun k => (lam k : 𝕜)) * B0_mat := by rw [hmul]; simp
      have hR : U.1ᴴ * (B.1 * A.1) * U.1 = B0_mat * Matrix.diagonal (fun k => (lam k : 𝕜)) := by
        rw [hspec]; change U.1ᴴ * ((U.1 * B0_mat * U.1ᴴ) * (U.1 * Matrix.diagonal (fun k => (lam k : 𝕜)) * U.1ᴴ)) * U.1 = _
        calc U.1ᴴ * ((U.1 * B0_mat * U.1ᴴ) * (U.1 * Matrix.diagonal (fun k => (lam k : 𝕜)) * U.1ᴴ)) * U.1
            = (U.1ᴴ * U.1) * B0_mat * (U.1ᴴ * U.1) * Matrix.diagonal (fun k => (lam k : 𝕜)) * (U.1ᴴ * U.1) := by
              simp [Matrix.mul_assoc]
          _ = B0_mat * Matrix.diagonal (fun k => (lam k : 𝕜)) := by rw [hmul]; simp
      rw [← hL, ← hR, h1]
    have hij_entry := congrFun (congrFun hconj_comm i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, B0_mat, Matrix.of_apply,
      true_and, true_or, ↓reduceIte, mul_one, one_mul] at hij_entry
    exact hne (RCLike.ofReal_injective hij_entry)
  let Y := matPoly P A
  classical
  let offSpec : Finset ℝ :=
    (Finset.univ.filter fun k : Fin n => P.p.eval (lam k) ≠ y).image (fun k => |P.p.eval (lam k) - y|)
  let gap : ℝ := if h : offSpec.Nonempty then offSpec.min' h else 1
  have hgap_pos : 0 < gap := by
    unfold gap
    split_ifs with h
    · obtain ⟨k, hk, heq_min⟩ := Finset.mem_image.mp (Finset.min'_mem offSpec h)
      rw [← heq_min]
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hk).2)
    · exact zero_lt_one
  have hcomm_of_preimage : ∀ (t : ℝ), 0 < t → t < gap / 2 → ∀ (A' : HermitianMat 𝕜 n),
      (matPoly P A').1 = Y.1 + (t : 𝕜) • B.1 → A'.1 * B.1 = B.1 * A'.1 := by
    intro t ht0 htgap A' hA'
    have hcomm_Yt : A'.1 * (Y.1 + (t : 𝕜) • B.1) = (Y.1 + (t : 𝕜) • B.1) * A'.1 := by
      rw [← hA']
      change A'.1 * Polynomial.aeval A'.1 (P.p.map (algebraMap ℝ 𝕜)) =
        Polynomial.aeval A'.1 (P.p.map (algebraMap ℝ 𝕜)) * A'.1
      have hgen : ∀ q : ℝ[X], A'.1 * Polynomial.aeval A'.1 (q.map (algebraMap ℝ 𝕜)) =
          Polynomial.aeval A'.1 (q.map (algebraMap ℝ 𝕜)) * A'.1 := by
        intro q
        induction q using Polynomial.induction_on' with
        | add p1 p2 ih1 ih2 =>
          rw [Polynomial.map_add, map_add, Matrix.mul_add, Matrix.add_mul, ih1, ih2]
        | monomial m c =>
          rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
            smul_mul_assoc, one_mul, Matrix.mul_smul, Matrix.smul_mul, ← pow_succ', ← pow_succ]
      exact hgen P.p
    let S_other : Finset ℝ := (Finset.univ.filter fun k : Fin n => k ≠ i ∧ k ≠ j).image (fun k => P.p.eval (lam k))
    let S_t : Finset ℝ := insert (y + t) (insert (y - t) S_other)
    let fL : ℝ → ℝ := fun s => if s = y + t then t else if s = y - t then -t else 0
    let L : ℝ[X] := Lagrange.interpolate S_t id fL
    have hL_eval : ∀ s ∈ S_t, L.eval s = fL s := fun s hs =>
      Lagrange.eval_interpolate_at_node fL (fun _ _ _ _ h => h) hs
    have hypt_ne : ∀ k : Fin n, P.p.eval (lam k) ≠ y + t := by
      intro k hk
      by_cases hky : P.p.eval (lam k) = y
      · linarith
      · have hmem : |P.p.eval (lam k) - y| ∈ offSpec :=
          Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hky⟩, rfl⟩
        have hle : gap ≤ |P.p.eval (lam k) - y| := by
          unfold gap; rw [dite_eq_left ⟨_, hmem⟩]; exact Finset.min'_le _ _ hmem
        rw [hk, show y + t - y = t by ring, abs_of_pos ht0] at hle
        linarith
    have hymt_ne : ∀ k : Fin n, P.p.eval (lam k) ≠ y - t := by
      intro k hk
      by_cases hky : P.p.eval (lam k) = y
      · linarith
      · have hmem : |P.p.eval (lam k) - y| ∈ offSpec :=
          Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hky⟩, rfl⟩
        have hle : gap ≤ |P.p.eval (lam k) - y| := by
          unfold gap; rw [dite_eq_left ⟨_, hmem⟩]; exact Finset.min'_le _ _ hmem
        rw [hk, show y - t - y = -t by ring, abs_neg, abs_of_pos ht0] at hle
        linarith
    let Dt : Matrix (Fin n) (Fin n) 𝕜 :=
      Matrix.diagonal (fun k => ((P.p.eval (lam k) : ℝ) : 𝕜)) + (t : 𝕜) • B0_mat
    have hij_ne : i ≠ j := fun h => hne (congrArg lam h)
    have hDt_eig_gen : ∀ (v : Fin n → 𝕜) (μ : ℝ), Dt *ᵥ v = (μ : 𝕜) • v →
        ∀ q : ℝ[X], Polynomial.aeval Dt (q.map (algebraMap ℝ 𝕜)) *ᵥ v = ((q.eval μ : ℝ) : 𝕜) • v := by
      intro v μ hv q
      induction q using Polynomial.induction_on' with
      | add p1 p2 ih1 ih2 =>
        rw [Polynomial.map_add, map_add, Matrix.add_mulVec, ih1, ih2, ← add_smul]
        simp
      | monomial m c =>
        rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
          smul_mul_assoc, one_mul, Matrix.smul_mulVec]
        have hpow : ∀ m : ℕ, (Dt ^ m) *ᵥ v = ((μ ^ m : ℝ) : 𝕜) • v := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ', ← Matrix.mulVec_mulVec, ihm, Matrix.mulVec_smul, hv, smul_smul]
            congr 1; push_cast; ring
        rw [hpow m, smul_smul]
        congr 1; simp [Polynomial.eval_monomial]
    have hB0_single_i : B0_mat *ᵥ Pi.single i (1 : 𝕜) = Pi.single j 1 := by
      ext a
      rw [Matrix.mulVec_single_one]
      simp only [B0_mat, Pi.single_apply]
      by_cases haj : a = j
      · subst haj; simp
      · simp [haj, hij_ne]
    have hB0_single_j : B0_mat *ᵥ Pi.single j (1 : 𝕜) = Pi.single i 1 := by
      ext a
      rw [Matrix.mulVec_single_one]
      simp only [B0_mat, Pi.single_apply]
      by_cases hai : a = i
      · subst hai; simp
      · simp [hai, hij_ne.symm]
    have hB0_single_other : ∀ k : Fin n, k ≠ i → k ≠ j → B0_mat *ᵥ Pi.single k (1 : 𝕜) = 0 := by
      intro k hki hkj
      ext a
      rw [Matrix.mulVec_single_one]
      simp [B0_mat, hki, hkj]
    have hdiag_single : ∀ k : Fin n,
        Matrix.diagonal (fun m => ((P.p.eval (lam m) : ℝ) : 𝕜)) *ᵥ Pi.single k (1 : 𝕜) =
          ((P.p.eval (lam k) : ℝ) : 𝕜) • Pi.single k 1 := by
      intro k
      ext a
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hak : a = k
      · subst hak; simp
      · simp [hak]
    have hDt_plus : Dt *ᵥ (Pi.single i (1 : 𝕜) + Pi.single j 1) =
        ((y + t : ℝ) : 𝕜) • (Pi.single i 1 + Pi.single j 1) := by
      dsimp only [Dt]
      rw [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add,
        hdiag_single i, hdiag_single j, Matrix.smul_mulVec, Matrix.smul_mulVec,
        hB0_single_i, hB0_single_j]
      have hlamj : P.p.eval (lam j) = y := heq.symm
      rw [hlamj]
      ext a; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RCLike.ofReal_add]; ring
    have hDt_minus : Dt *ᵥ (Pi.single i (1 : 𝕜) - Pi.single j 1) =
        ((y - t : ℝ) : 𝕜) • (Pi.single i 1 - Pi.single j 1) := by
      dsimp only [Dt]
      rw [Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sub,
        hdiag_single i, hdiag_single j, Matrix.smul_mulVec, Matrix.smul_mulVec,
        hB0_single_i, hB0_single_j]
      have hlamj : P.p.eval (lam j) = y := heq.symm
      rw [hlamj]
      ext a; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RCLike.ofReal_sub, y]; ring
    have hDt_other : ∀ k : Fin n, k ≠ i → k ≠ j →
        Dt *ᵥ Pi.single k (1 : 𝕜) = ((P.p.eval (lam k) : ℝ) : 𝕜) • Pi.single k 1 := by
      intro k hki hkj
      dsimp only [Dt]
      rw [Matrix.add_mulVec, hdiag_single k, Matrix.smul_mulVec, hB0_single_other k hki hkj,
        smul_zero, add_zero]
    have hLDt_eq : Polynomial.aeval Dt (L.map (algebraMap ℝ 𝕜)) = (t : 𝕜) • B0_mat := by
      have hcol : ∀ k : Fin n,
          Polynomial.aeval Dt (L.map (algebraMap ℝ 𝕜)) *ᵥ Pi.single k (1 : 𝕜) =
            ((t : 𝕜) • B0_mat) *ᵥ Pi.single k (1 : 𝕜) := by
        intro k
        have hLp : Polynomial.aeval Dt (L.map (algebraMap ℝ 𝕜)) *ᵥ (Pi.single i (1 : 𝕜) + Pi.single j 1) =
            (t : 𝕜) • (Pi.single i 1 + Pi.single j 1) := by
          rw [hDt_eig_gen _ (y + t) hDt_plus L, hL_eval (y + t) (Finset.mem_insert_self _ _)]
          simp [fL]
        have hLm : Polynomial.aeval Dt (L.map (algebraMap ℝ 𝕜)) *ᵥ (Pi.single i (1 : 𝕜) - Pi.single j 1) =
            (-(t : 𝕜)) • (Pi.single i 1 - Pi.single j 1) := by
          rw [hDt_eig_gen _ (y - t) hDt_minus L,
            hL_eval (y - t) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))]
          have hne_pm : y - t ≠ y + t := by linarith
          simp [fL, hne_pm]
        by_cases hki : k = i
        · subst hki
          have hadd := congrArg₂ (· + ·) hLp hLm
          rw [← Matrix.mulVec_add] at hadd
          have hvec : (Pi.single k (1 : 𝕜) + Pi.single j (1 : 𝕜) : Fin n → 𝕜) +
              (Pi.single k 1 - Pi.single j 1) = (2 : 𝕜) • Pi.single k 1 := by
            ext x; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
          have hrhs : (t : 𝕜) • (Pi.single k (1 : 𝕜) + Pi.single j (1 : 𝕜) : Fin n → 𝕜) +
              (-(t : 𝕜)) • (Pi.single k 1 - Pi.single j 1) = (2 : 𝕜) • ((t : 𝕜) • Pi.single j 1) := by
            ext x; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [hvec, hrhs, Matrix.mulVec_smul] at hadd
          have h2 : (2 : 𝕜) ≠ 0 := by norm_num
          rw [smul_right_injective (Fin n → 𝕜) h2 hadd, Matrix.smul_mulVec, hB0_single_i]
        · by_cases hkj : k = j
          · subst hkj
            have hsub := congrArg₂ (· - ·) hLp hLm
            rw [← Matrix.mulVec_sub] at hsub
            have hvec : (Pi.single i (1 : 𝕜) + Pi.single k (1 : 𝕜) : Fin n → 𝕜) -
                (Pi.single i 1 - Pi.single k 1) = (2 : 𝕜) • Pi.single k 1 := by
              ext x; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
            have hrhs : (t : 𝕜) • (Pi.single i (1 : 𝕜) + Pi.single k (1 : 𝕜) : Fin n → 𝕜) -
                (-(t : 𝕜)) • (Pi.single i 1 - Pi.single k 1) = (2 : 𝕜) • ((t : 𝕜) • Pi.single i 1) := by
              ext x; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
            rw [hvec, hrhs, Matrix.mulVec_smul] at hsub
            have h2 : (2 : 𝕜) ≠ 0 := by norm_num
            rw [smul_right_injective (Fin n → 𝕜) h2 hsub, Matrix.smul_mulVec, hB0_single_j]
          · rw [hDt_eig_gen _ (P.p.eval (lam k)) (hDt_other k hki hkj) L]
            have hmem : P.p.eval (lam k) ∈ S_t :=
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
                ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki, hkj⟩, rfl⟩))
            rw [hL_eval _ hmem]
            simp only [fL, ite_eq_right (hypt_ne k), ite_eq_right (hymt_ne k),
              RCLike.ofReal_zero, zero_smul, Matrix.smul_mulVec, hB0_single_other k hki hkj, smul_zero]
      ext a k
      have h := congrFun (hcol k) a
      rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h
      exact h
    have hLYt : Polynomial.aeval (Y.1 + (t : 𝕜) • B.1) (L.map (algebraMap ℝ 𝕜)) = (t : 𝕜) • B.1 := by
      have hYt_eq : Y.1 + (t : 𝕜) • B.1 = U.1 * Dt * U.1ᴴ := by
        have hYeq : Y.1 = U.1 * Matrix.diagonal (fun k => ((P.p.eval (lam k) : ℝ) : 𝕜)) * U.1ᴴ :=
          congrArg Subtype.val (show Y = (HermitianMat.diag (fun k => P.p.eval (lam k))).conj U by
            conv_lhs => rw [show Y = matPoly P A from rfl, HermitianMat.spectral_eq_conj_sortedDiag A]
            rw [matPoly_conj, matPoly_diag])
        rw [hYeq]
        change U.1 * Matrix.diagonal (fun k => ((P.p.eval (lam k) : ℝ) : 𝕜)) * U.1ᴴ +
          (t : 𝕜) • (U.1 * B0_mat * U.1ᴴ) = U.1 * Dt * U.1ᴴ
        simp only [Dt, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [hYt_eq]
      have hmul : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
      have hmul2 : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
      have hpow : ∀ m : ℕ, (U.1 * Dt * U.1ᴴ) ^ m = U.1 * Dt ^ m * U.1ᴴ := by
        intro m
        induction m with
        | zero => simp [hmul2]
        | succ m ih =>
          rw [pow_succ, pow_succ, ih]
          calc U.1 * Dt ^ m * U.1ᴴ * (U.1 * Dt * U.1ᴴ)
              = U.1 * Dt ^ m * (U.1ᴴ * U.1) * Dt * U.1ᴴ := by simp [Matrix.mul_assoc]
            _ = U.1 * (Dt ^ m * Dt) * U.1ᴴ := by rw [hmul, Matrix.mul_one]; simp [Matrix.mul_assoc]
      have hconj_eval : ∀ q : ℝ[X], Polynomial.aeval (U.1 * Dt * U.1ᴴ) (q.map (algebraMap ℝ 𝕜)) =
          U.1 * Polynomial.aeval Dt (q.map (algebraMap ℝ 𝕜)) * U.1ᴴ := by
        intro q
        induction q using Polynomial.induction_on' with
        | add p1 p2 ih1 ih2 =>
          rw [Polynomial.map_add, map_add, map_add, ih1, ih2, Matrix.mul_add, Matrix.add_mul]
        | monomial m c =>
          rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
            Algebra.algebraMap_eq_smul_one, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul,
            hpow m, Matrix.mul_smul, Matrix.smul_mul]
      rw [hconj_eval L, hLDt_eq, Matrix.mul_smul, Matrix.smul_mul]; rfl
    have hcomm_L : A'.1 * Polynomial.aeval (Y.1 + (t : 𝕜) • B.1) (L.map (algebraMap ℝ 𝕜)) =
        Polynomial.aeval (Y.1 + (t : 𝕜) • B.1) (L.map (algebraMap ℝ 𝕜)) * A'.1 := by
      have hgen : ∀ q : ℝ[X], A'.1 * Polynomial.aeval (Y.1 + (t : 𝕜) • B.1) (q.map (algebraMap ℝ 𝕜)) =
          Polynomial.aeval (Y.1 + (t : 𝕜) • B.1) (q.map (algebraMap ℝ 𝕜)) * A'.1 := by
        intro q
        induction q using Polynomial.induction_on' with
        | add p1 p2 ih1 ih2 =>
          rw [Polynomial.map_add, map_add, Matrix.mul_add, Matrix.add_mul, ih1, ih2]
        | monomial m c =>
          rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
            smul_mul_assoc, one_mul, Matrix.mul_smul, Matrix.smul_mul]
          congr 1
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ, ← Matrix.mul_assoc, ihm, Matrix.mul_assoc, hcomm_Yt, ← Matrix.mul_assoc]
      exact hgen L
    rw [hLYt, Matrix.mul_smul, Matrix.smul_mul] at hcomm_L
    have ht_ne : (t : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (ne_of_gt ht0)
    exact smul_right_injective (Matrix (Fin n) (Fin n) 𝕜) ht_ne hcomm_L
  have hopen_nc : IsOpen { X : HermitianMat 𝕜 n | X.1 * B.1 ≠ B.1 * X.1 } :=
    isClosed_diagonal.isOpen_compl.preimage ((continuous_subtypeVal.mul continuous_const).prodMk
      (continuous_const.mul continuous_subtypeVal))
  have hmem_im : (matPoly P) '' { X : HermitianMat 𝕜 n | X.1 * B.1 ≠ B.1 * X.1 } ∈ 𝓝 Y := by
    have hrange : closure (Set.range (matPoly (𝕜 := 𝕜) (n := n) P)) = Set.univ := by
      rw [Set.range_eq_univ.mpr (surjective_matPoly P), closure_univ]
    have h := hA { X : HermitianMat 𝕜 n | X.1 * B.1 ≠ B.1 * X.1 } (hopen_nc.mem_nhds hnot_comm)
    rwa [hrange, nhdsWithin_univ] at h
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmem_im
  let t := min (gap / 4) (δ / (2 * (‖B.1‖ + 1)))
  have ht0 : 0 < t := lt_min (by linarith) (div_pos hδ (by positivity))
  have htgap : t < gap / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hYt_herm : (Y.1 + (t : 𝕜) • B.1).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Y.2.eq, B.2.eq]
    simp [RCLike.star_def]
  let Yt : HermitianMat 𝕜 n := ⟨Y.1 + (t : 𝕜) • B.1, hYt_herm⟩
  have hYt_in : Yt ∈ Metric.ball Y δ := by
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
    have hsub : Yt.1 - Y.1 = (t : 𝕜) • B.1 := by simp [Yt]
    rw [hsub, norm_smul, RCLike.norm_ofReal, abs_of_pos ht0]
    have htle : t ≤ δ / (2 * (‖B.1‖ + 1)) := min_le_right _ _
    calc t * ‖B.1‖ ≤ (δ / (2 * (‖B.1‖ + 1))) * ‖B.1‖ := mul_le_mul_of_nonneg_right htle (norm_nonneg _)
      _ < (δ / (2 * (‖B.1‖ + 1))) * (2 * (‖B.1‖ + 1)) := by
          apply mul_lt_mul_of_pos_left (by linarith [norm_nonneg B.1])
          exact div_pos hδ (by positivity)
      _ = δ := div_mul_cancel₀ δ (by positivity)
  obtain ⟨A', hA'_nc, hA'_eq⟩ := hball hYt_in
  exact hA'_nc (hcomm_of_preimage t ht0 htgap A' (congrArg Subtype.val hA'_eq))

/-- Necessity (part 2): if A ∈ openLocus (matPoly P), then no eigenvalue of A is a local extremum of P.p. -/
lemma no_localExtr_of_mem_openLocus (P : OddPosLeadPoly) {A : HermitianMat 𝕜 n}
    (hA : A ∈ openLocus (matPoly (𝕜 := 𝕜) (n := n) P)) :
    ∀ i : Fin n, ¬ IsLocalExtr P.p.eval (HermitianMat.sortedEig A i) := by
  have hnoColl := no_collision_of_mem_openLocus P hA
  intro i hextr
  let u := HermitianMat.sortedEig A i
  let Y := matPoly P A
  have hother : ∀ k : Fin n, HermitianMat.sortedEig A k ≠ u →
      ∃ εk > 0, ∃ ηk > 0, ∀ x, |x - HermitianMat.sortedEig A k| < εk → ηk < |P.p.eval x - P.p.eval u| := by
    intro k hk
    have hne : P.p.eval (HermitianMat.sortedEig A k) ≠ P.p.eval u := hnoColl k i hk
    let ηk := |P.p.eval (HermitianMat.sortedEig A k) - P.p.eval u| / 2
    have hηk : 0 < ηk := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
    have hcont : ContinuousAt (fun x => |P.p.eval x - P.p.eval u|) (HermitianMat.sortedEig A k) :=
      (P.p.continuous.continuousAt.sub continuousAt_const).abs
    obtain ⟨εk, hεk, hball⟩ := Metric.eventually_nhds_iff.mp
      (hcont.eventually (Ioi_mem_nhds (half_lt_self (abs_pos.mpr (sub_ne_zero.mpr hne)))))
    exact ⟨εk, hεk, ηk, hηk, fun x hx => hball (by rwa [Real.dist_eq])⟩
  have hεη : ∃ ε > 0, ∃ η > 0,
      (∀ k : Fin n, HermitianMat.sortedEig A k ≠ u →
        ∀ x, |x - HermitianMat.sortedEig A k| < ε → η < |P.p.eval x - P.p.eval u|) ∧
      ((∀ x, |x - u| < ε → P.p.eval u ≤ P.p.eval x) ∨
       (∀ x, |x - u| < ε → P.p.eval x ≤ P.p.eval u)) := by
    have hεu : ∃ εu > 0, (∀ x, |x - u| < εu → P.p.eval u ≤ P.p.eval x) ∨
        (∀ x, |x - u| < εu → P.p.eval x ≤ P.p.eval u) := by
      rcases hextr with hmin | hmax
      · obtain ⟨εu, hεu, h⟩ := Metric.eventually_nhds_iff.mp hmin
        exact ⟨εu, hεu, Or.inl fun x hx => h (by rwa [Real.dist_eq])⟩
      · obtain ⟨εu, hεu, h⟩ := Metric.eventually_nhds_iff.mp hmax
        exact ⟨εu, hεu, Or.inr fun x hx => h (by rwa [Real.dist_eq])⟩
    obtain ⟨εu, hεu, hu_side⟩ := hεu
    classical
    have hpick : ∀ k : Fin n, ∃ εk > 0, ∃ ηk > 0,
        HermitianMat.sortedEig A k ≠ u → ∀ x, |x - HermitianMat.sortedEig A k| < εk → ηk < |P.p.eval x - P.p.eval u| := by
      intro k
      by_cases hk : HermitianMat.sortedEig A k ≠ u
      · obtain ⟨εk, hεk, ηk, hηk, h⟩ := hother k hk
        exact ⟨εk, hεk, ηk, hηk, fun _ => h⟩
      · exact ⟨1, zero_lt_one, 1, zero_lt_one, fun h => absurd h hk⟩
    choose εf hεf ηf hηf hf using hpick
    let ε := min εu ((Finset.univ.image εf).min' (Finset.image_nonempty.mpr ⟨i, Finset.mem_univ i⟩))
    let η := (Finset.univ.image ηf).min' (Finset.image_nonempty.mpr ⟨i, Finset.mem_univ i⟩)
    have hε_pos : 0 < ε := by
      refine lt_min hεu ?_
      have hne_im : (Finset.univ.image εf).Nonempty := Finset.image_nonempty.mpr ⟨i, Finset.mem_univ i⟩
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image εf) hne_im)
      change 0 < (Finset.univ.image εf).min' hne_im
      rw [← hk]; exact hεf k
    have hη_pos : 0 < η := by
      have hne_im : (Finset.univ.image ηf).Nonempty := Finset.image_nonempty.mpr ⟨i, Finset.mem_univ i⟩
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne_im)
      change 0 < (Finset.univ.image ηf).min' hne_im
      rw [← hk]; exact hηf k
    refine ⟨ε, hε_pos, η, hη_pos, ?_, ?_⟩
    · intro k hk x hx
      have hε_le : ε ≤ εf k := (min_le_right _ _).trans
        (Finset.min'_le _ _ (Finset.mem_image_of_mem εf (Finset.mem_univ k)))
      have hη_le : η ≤ ηf k := Finset.min'_le _ _ (Finset.mem_image_of_mem ηf (Finset.mem_univ k))
      exact lt_of_le_of_lt hη_le (hf k hk x (lt_of_lt_of_le hx hε_le))
    · rcases hu_side with hmin | hmax
      · exact Or.inl fun x hx => hmin x (lt_of_lt_of_le hx (min_le_left _ _))
      · exact Or.inr fun x hx => hmax x (lt_of_lt_of_le hx (min_le_left _ _))
  obtain ⟨ε, hε, η, hη, hfar, hside⟩ := hεη
  have hmem_im : (matPoly P) '' Metric.ball A ε ∈ 𝓝 Y := by
    have hrange : closure (Set.range (matPoly (𝕜 := 𝕜) (n := n) P)) = Set.univ := by
      rw [Set.range_eq_univ.mpr (surjective_matPoly P), closure_univ]
    have h := hA (Metric.ball A ε) (Metric.ball_mem_nhds A hε)
    rwa [hrange, nhdsWithin_univ] at h
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmem_im
  have hpert : ∀ (s : ℝ), |s| = min (η / 2) (δ / 2) →
      ∃ (A' : HermitianMat 𝕜 n) (k : Fin n),
        P.p.eval (HermitianMat.sortedEig A' k) = P.p.eval u + s ∧
        |HermitianMat.sortedEig A' k - HermitianMat.sortedEig A k| < ε := by
    intro s hs_abs
    have hYs_herm : (Y.1 + (s : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Y.2.eq,
        Matrix.conjTranspose_one]
      simp [RCLike.star_def]
    let Ys : HermitianMat 𝕜 n := ⟨Y.1 + (s : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜), hYs_herm⟩
    have hYs_in : Ys ∈ Metric.ball Y δ := by
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
      have hsub : Ys.1 - Y.1 = (s : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜) := by simp [Ys]
      rw [hsub, norm_smul, RCLike.norm_ofReal, hs_abs]
      have h1_le : ‖(1 : Matrix (Fin n) (Fin n) 𝕜)‖ ≤ 1 := by
        have hle : ‖(HermitianMat.diag (𝕜 := 𝕜) (fun _ : Fin n => (1 : ℝ))).1‖ ≤ 1 := by
          rw [HermitianMat.opNorm_le_iff _ zero_le_one]
          intro k; rw [HermitianMat.sortedEig_diag monotone_const]; simp
        simpa [HermitianMat.diag, Matrix.diagonal_one] using hle
      calc min (η / 2) (δ / 2) * ‖(1 : Matrix (Fin n) (Fin n) 𝕜)‖
          ≤ min (η / 2) (δ / 2) * 1 := mul_le_mul_of_nonneg_left h1_le (le_of_lt (lt_min (half_pos hη) (half_pos hδ)))
        _ = min (η / 2) (δ / 2) := mul_one _
        _ < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
    obtain ⟨A', hA'_ball, hA'_eq⟩ := hball hYs_in
    let bA := HermitianMat.sortedBasis A
    let bA' := HermitianMat.sortedBasis A'
    have hne0 : bA i ≠ 0 := bA.orthonormal.ne_zero i
    have hex_k : ∃ k : Fin n, ⟪bA' k, bA i⟫_𝕜 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne0 (by rw [← bA'.sum_repr' (bA i)]; simp [hall])
    obtain ⟨k, hk⟩ := hex_k
    have hYs_bA : Ys.1.toEuclideanLin (bA i) = ((P.p.eval u + s : ℝ) : 𝕜) • bA i := by
      change (Y.1 + (s : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜)).toEuclideanLin (bA i) = _
      rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        toEuclideanLin_matPoly_sortedBasis P A i]
      have h1 : (1 : Matrix (Fin n) (Fin n) 𝕜).toEuclideanLin (bA i) = bA i := by simp
      rw [h1, ← add_smul, RCLike.ofReal_add]
    have hYs_bA' : Ys.1.toEuclideanLin (bA' k) = ((P.p.eval (HermitianMat.sortedEig A' k) : ℝ) : 𝕜) • bA' k := by
      rw [← hA'_eq]; exact toEuclideanLin_matPoly_sortedBasis P A' k
    have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr Ys.2) (bA' k) (bA i)
    rw [hYs_bA', hYs_bA, inner_smul_left, inner_smul_right] at hsym
    simp only [RCLike.conj_ofReal] at hsym
    have heq_eig : P.p.eval (HermitianMat.sortedEig A' k) = P.p.eval u + s :=
      RCLike.ofReal_injective (mul_right_cancel₀ hk hsym)
    have hweyl : |HermitianMat.sortedEig A' k - HermitianMat.sortedEig A k| < ε := by
      have h1 := HermitianMat.weyl_ineq A' A k
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hA'_ball
      exact lt_of_le_of_lt h1 hA'_ball
    exact ⟨A', k, heq_eig, hweyl⟩
  rcases hside with hmin | hmax
  · let s := -(min (η / 2) (δ / 2))
    have hs_abs : |s| = min (η / 2) (δ / 2) := by
      simp [s, abs_of_pos (lt_min (half_pos hη) (half_pos hδ))]
    obtain ⟨A', k, hk, hweyl⟩ := hpert s hs_abs
    by_cases hku : HermitianMat.sortedEig A k = u
    · rw [hku] at hweyl
      have hle := hmin (HermitianMat.sortedEig A' k) hweyl
      have hs_neg : s < 0 := neg_neg_of_pos (lt_min (half_pos hη) (half_pos hδ))
      linarith
    · have hgt := hfar k hku (HermitianMat.sortedEig A' k) hweyl
      rw [hk, show P.p.eval u + s - P.p.eval u = s by ring, hs_abs] at hgt
      have : min (η / 2) (δ / 2) < η := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη)
      linarith
  · let s := min (η / 2) (δ / 2)
    have hs_abs : |s| = min (η / 2) (δ / 2) :=
      abs_of_pos (lt_min (half_pos hη) (half_pos hδ))
    obtain ⟨A', k, hk, hweyl⟩ := hpert s hs_abs
    by_cases hku : HermitianMat.sortedEig A k = u
    · rw [hku] at hweyl
      have hle := hmax (HermitianMat.sortedEig A' k) hweyl
      have hs_pos : 0 < s := lt_min (half_pos hη) (half_pos hδ)
      linarith
    · have hgt := hfar k hku (HermitianMat.sortedEig A' k) hweyl
      rw [hk, show P.p.eval u + s - P.p.eval u = s by ring, hs_abs] at hgt
      have : min (η / 2) (δ / 2) < η := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη)
      linarith

/-- Lemma 1 of MATRIX-POLYNOMIAL.md (§1):
For any real odd-degree polynomial P and any n ≥ 0, the robust open locus and the
pointwise open locus of matPoly P coincide and equal the spectral open-locus set. -/
theorem openLocus_matPoly_eq (P : OddPosLeadPoly) :
    openLocus (matPoly (𝕜 := 𝕜) (n := n) P) = { A : HermitianMat 𝕜 n | IsSpectralOpen P A } := by
  apply Set.Subset.antisymm
  · intro A hA
    exact ⟨no_localExtr_of_mem_openLocus P hA, no_collision_of_mem_openLocus P hA⟩
  · exact (isSpectralOpen_subset_robustLocus P).trans (robustLocus_subset_openLocus _)

theorem robustLocus_matPoly_eq (P : OddPosLeadPoly) :
    robustLocus (matPoly (𝕜 := 𝕜) (n := n) P) = { A : HermitianMat 𝕜 n | IsSpectralOpen P A } := by
  apply Set.Subset.antisymm
  · rw [← openLocus_matPoly_eq P]
    exact robustLocus_subset_openLocus _
  · exact isSpectralOpen_subset_robustLocus P

theorem robustLocus_eq_openLocus_matPoly (P : OddPosLeadPoly) :
    robustLocus (matPoly (𝕜 := 𝕜) (n := n) P) = openLocus (matPoly (𝕜 := 𝕜) (n := n) P) := by
  rw [robustLocus_matPoly_eq, openLocus_matPoly_eq]

end StructureCompetition.MatrixPolynomial
