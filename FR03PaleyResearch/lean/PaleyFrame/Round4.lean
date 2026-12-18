/-
Round 4 (results_round4.md, Theorem 9): unions of R arithmetic progressions with a common step d,
each of length L ≤ p^{3/4−δ}, have ρ(S) → 0. This file formalizes the linear-algebra skeleton:

* toeplitz_bilin_le  (Lemma 1, discrete version): a rectangular Toeplitz block (t(i−j)) has
  |u* T v| ≤ M‖u‖‖v‖ whenever its symbol F(ξ) = Σ_k t(k) e(kξ/N) is ≤ M at all N-th roots of
  unity, N ≥ n₁+n₂−1. Fully proved (discrete Fourier orthogonality + Parseval + Cauchy–Schwarz).
* Qf_blocks_le       (Lemma 2): if every block of A_S w.r.t. a partition into R pieces has norm ≤ B,
  then |fᵀA_S f| ≤ R·B‖f‖².
* ap_block_le        : each block of A_S between two common-step progressions is a Toeplitz block,
  so it is bounded by the discrete symbol of k ↦ χ(c+k).
* theorem9_condLE    : the assembly. The analytic input (Gauss-sum completion + Burgess's bound for
  partial Gaussian sums, Burgess 1988 / Heath-Brown–Pierce Thm 1.4, results_round4.md Lemma 2) is
  the explicit hypothesis HB: |Σ_{|k|<L} χ(c+k) e(kξ/N)| ≤ M for all c and all ξ < N.
-/
import PaleyFrame.ProgressionPlus

open Complex Finset
open scoped ComplexConjugate

namespace PaleyFrame

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false


/-- e_N(m) = exp(2πi m/N). -/
noncomputable def eN (N : ℕ) (m : ℤ) : ℂ := Complex.exp (2 * Real.pi * I * m / N)

lemma eN_add (N : ℕ) (a b : ℤ) : eN N (a + b) = eN N a * eN N b := by
  unfold eN; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma conj_eN (N : ℕ) (m : ℤ) : conj (eN N m) = eN N (-m) := by
  unfold eN; rw [← Complex.exp_conj]; congr 1
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_natCast, map_intCast]; push_cast; ring

lemma norm_eN (N : ℕ) (m : ℤ) : ‖eN N m‖ = 1 := by
  unfold eN
  rw [Complex.norm_exp]
  have : (2 * Real.pi * I * (m : ℂ) / (N : ℂ)).re = 0 := by
    rw [show (2 * Real.pi * I * (m : ℂ) / (N : ℂ)) = ((2 * Real.pi * m / N : ℝ) : ℂ) * I by push_cast; ring]
    simp
  rw [this, Real.exp_zero]

lemma orth (N : ℕ) (hN : 0 < N) (m : ℤ) (hm1 : -(N : ℤ) < m) (hm2 : m < N) :
    ∑ ξ ∈ range N, eN N (m * ξ) = if m = 0 then (N : ℂ) else 0 := by
  split_ifs with h0
  · subst h0; simp [eN]
  · set z := eN N m with hz
    have hpow : ∀ ξ : ℕ, eN N (m * ξ) = z ^ ξ := by
      intro ξ; rw [hz]; unfold eN; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    simp_rw [hpow]
    have hzN : z ^ N = 1 := by
      rw [hz]; unfold eN; rw [← Complex.exp_nat_mul]
      have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
      rw [show (N : ℂ) * (2 * Real.pi * I * (m : ℂ) / (N : ℂ)) = (m : ℂ) * (2 * Real.pi * I) by
        field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I m
    have hz1 : z ≠ 1 := by
      intro h1
      rw [hz] at h1; unfold eN at h1
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
      have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
      have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmn : (m : ℂ) = n * N := by
        have := hn
        field_simp at this
        linear_combination this
      have hmn' : m = n * N := by exact_mod_cast hmn
      rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
      · have : n * (N : ℤ) ≤ -(N : ℤ) := by nlinarith
        omega
      · subst hn0; simp at hmn'; exact h0 hmn'
      · have : (N : ℤ) ≤ n * (N : ℤ) := by nlinarith
        omega
    rw [geom_sum_eq hz1, hzN, sub_self, zero_div]

lemma eN_mul_eN (N : ℕ) (a b : ℤ) : eN N a * eN N b = eN N (a + b) := (eN_add N a b).symm

/-- Discrete Parseval for a vector supported on [0,n), n ≤ N. -/
lemma parseval_eN (N n : ℕ) (hN0 : 0 < N) (hn : n ≤ N) (u : ℕ → ℂ) :
    ∑ ξ ∈ range N, ‖∑ i ∈ range n, u i * eN N (i * ξ)‖ ^ 2 = N * ∑ i ∈ range n, ‖u i‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.conj_mul']
  have key : ∀ ξ : ℕ, conj (∑ i ∈ range n, u i * eN N (i * ξ)) * (∑ i ∈ range n, u i * eN N (i * ξ)) =
      ∑ i ∈ range n, ∑ i' ∈ range n, conj (u i) * u i' * eN N (((i' : ℤ) - i) * ξ) := by
    intro ξ
    rw [map_sum, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun i' _ => ?_
    rw [map_mul, conj_eN]
    rw [show conj (u i) * eN N (-((i : ℤ) * ξ)) * (u i' * eN N (i' * ξ)) =
      conj (u i) * u i' * (eN N (-((i : ℤ) * ξ)) * eN N (i' * ξ)) by ring, eN_mul_eN]
    congr 2; ring
  simp_rw [key]
  rw [sum_comm]
  have : ∀ i ∈ range n, ∑ ξ ∈ range N, ∑ i' ∈ range n, conj (u i) * u i' * eN N (((i' : ℤ) - i) * ξ)
      = (N : ℂ) * (conj (u i) * u i) := by
    intro i hi
    rw [sum_comm]
    simp_rw [← mul_sum]
    have hi' := mem_range.1 hi
    rw [sum_congr rfl fun i' hi'' => by
      rw [orth N hN0 ((i' : ℤ) - i) (by have := mem_range.1 hi''; omega) (by have := mem_range.1 hi''; omega)]]
    simp only [sub_eq_zero, Nat.cast_inj, mul_ite, mul_zero]
    rw [sum_ite_eq' (range n) i, if_pos hi]; ring
  rw [sum_congr rfl this, ← mul_sum]

/-- **Lemma 1 (Toeplitz blocks, discrete version).** If n₁ + n₂ ≤ N + 1 and the symbol
F(ξ) = ∑_{-n₂<k<n₁} t(k) e_N(kξ) satisfies |F(ξ)| ≤ M at all N-th roots of unity, then the
rectangular Toeplitz block (t(i-j))_{i<n₁, j<n₂} has |u* T v| ≤ M ‖u‖ ‖v‖. -/
theorem toeplitz_bilin_le (N n1 n2 : ℕ) (hN0 : 0 < N) (hN : n1 + n2 ≤ N + 1)
    (hn1 : n1 ≤ N) (hn2 : n2 ≤ N) (t : ℤ → ℂ)
    (u v : ℕ → ℂ) (M : ℝ)
    (hM : ∀ ξ ∈ range N, ‖∑ k ∈ Ioo (-(n2 : ℤ)) n1, t k * eN N (k * ξ)‖ ≤ M) :
    ‖∑ i ∈ range n1, ∑ j ∈ range n2, conj (u i) * t ((i : ℤ) - j) * v j‖ ≤
      M * Real.sqrt (∑ i ∈ range n1, ‖u i‖ ^ 2) * Real.sqrt (∑ j ∈ range n2, ‖v j‖ ^ 2) := by
  set U : ℕ → ℂ := fun ξ => ∑ i ∈ range n1, u i * eN N (i * ξ) with hU
  set V : ℕ → ℂ := fun ξ => ∑ j ∈ range n2, v j * eN N (j * ξ) with hV
  set F : ℕ → ℂ := fun ξ => ∑ k ∈ Ioo (-(n2 : ℤ)) n1, t k * eN N (k * ξ) with hF
  set B := ∑ i ∈ range n1, ∑ j ∈ range n2, conj (u i) * t ((i : ℤ) - j) * v j with hB
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (mem_range.2 hN0))
  -- the Fourier identity
  have expand : ∀ ξ : ℕ, conj (U ξ) * F ξ * V ξ =
      ∑ i ∈ range n1, ∑ k ∈ Ioo (-(n2 : ℤ)) n1, ∑ j ∈ range n2,
        conj (u i) * t k * v j * eN N ((k + j - i) * ξ) := by
    intro ξ
    have e1 : conj (U ξ) * F ξ * V ξ = ∑ i ∈ range n1, ∑ k ∈ Ioo (-(n2 : ℤ)) n1, ∑ j ∈ range n2,
        conj (u i * eN N (i * ξ)) * (t k * eN N (k * ξ)) * (v j * eN N (j * ξ)) := by
      simp only [hU, hF, hV, map_sum, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      simp only [mul_sum, sum_mul]
      exact Finset.sum_comm
    rw [e1]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
    rw [map_mul, conj_eN]
    rw [show conj (u i) * eN N (-((i : ℤ) * ξ)) * (t k * eN N (k * ξ)) * (v j * eN N (j * ξ)) =
      conj (u i) * t k * v j * (eN N (-((i : ℤ) * ξ)) * eN N (k * ξ) * eN N (j * ξ)) by ring,
      eN_mul_eN, eN_mul_eN]
    congr 2; ring
  have ident : ∑ ξ ∈ range N, conj (U ξ) * F ξ * V ξ = (N : ℂ) * B := by
    simp_rw [expand]
    rw [sum_comm]
    rw [hB, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm]
    rw [mul_sum]
    have hi' := mem_range.1 hi
    -- now ∑ k ∑ ξ ∑ j ; swap ξ and j
    refine (Finset.sum_congr rfl fun k _ => Finset.sum_comm).trans ?_
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    simp_rw [← mul_sum]
    rw [sum_congr rfl fun k hk => by
      rw [orth N hN0 (k + j - i) (by have := mem_Ioo.1 hk; omega) (by have := mem_Ioo.1 hk; omega)]]
    have hc : ∀ k : ℤ, (k + j - i = 0) ↔ ((i : ℤ) - j = k) := fun k => by omega
    simp only [hc, mul_ite, mul_zero]
    rw [sum_ite_eq (Ioo (-(n2 : ℤ)) n1) ((i : ℤ) - j), if_pos (by rw [mem_Ioo]; omega)]
    ring
  -- the estimate
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have h1 : (N : ℝ) * ‖B‖ ≤ M * ∑ ξ ∈ range N, ‖U ξ‖ * ‖V ξ‖ := by
    have : (N : ℝ) * ‖B‖ = ‖∑ ξ ∈ range N, conj (U ξ) * F ξ * V ξ‖ := by
      rw [ident, norm_mul]; simp
    rw [this, mul_sum]
    refine le_trans (norm_sum_le _ _) (sum_le_sum fun ξ hξ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have := hM ξ hξ
    have h0 : 0 ≤ ‖U ξ‖ := norm_nonneg _
    have h0' : 0 ≤ ‖V ξ‖ := norm_nonneg _
    nlinarith [mul_nonneg h0 h0']
  have h2 : ∑ ξ ∈ range N, ‖U ξ‖ * ‖V ξ‖ ≤
      Real.sqrt (∑ ξ ∈ range N, ‖U ξ‖ ^ 2) * Real.sqrt (∑ ξ ∈ range N, ‖V ξ‖ ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have pU : ∑ ξ ∈ range N, ‖U ξ‖ ^ 2 = N * ∑ i ∈ range n1, ‖u i‖ ^ 2 :=
    parseval_eN N n1 hN0 hn1 u
  have pV : ∑ ξ ∈ range N, ‖V ξ‖ ^ 2 = N * ∑ j ∈ range n2, ‖v j‖ ^ 2 :=
    parseval_eN N n2 hN0 hn2 v
  rw [pU, pV, Real.sqrt_mul hN'.le, Real.sqrt_mul hN'.le] at h2
  have hsN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN'.le
  have h3 : (N : ℝ) * ‖B‖ ≤ N * (M * Real.sqrt (∑ i ∈ range n1, ‖u i‖ ^ 2) *
      Real.sqrt (∑ j ∈ range n2, ‖v j‖ ^ 2)) := by
    calc (N : ℝ) * ‖B‖ ≤ M * ∑ ξ ∈ range N, ‖U ξ‖ * ‖V ξ‖ := h1
      _ ≤ M * (Real.sqrt N * Real.sqrt (∑ i ∈ range n1, ‖u i‖ ^ 2) *
          (Real.sqrt N * Real.sqrt (∑ j ∈ range n2, ‖v j‖ ^ 2))) := mul_le_mul_of_nonneg_left h2 hM0
      _ = _ := by
        rw [show M * (Real.sqrt N * Real.sqrt (∑ i ∈ range n1, ‖u i‖ ^ 2) *
          (Real.sqrt N * Real.sqrt (∑ j ∈ range n2, ‖v j‖ ^ 2))) = (Real.sqrt N * Real.sqrt N) *
          (M * Real.sqrt (∑ i ∈ range n1, ‖u i‖ ^ 2) * Real.sqrt (∑ j ∈ range n2, ‖v j‖ ^ 2)) by ring, hsN]
  exact le_of_mul_le_mul_left h3 hN'

section Blocks

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Lemma 2 (block combination).** -/
lemma Qf_blocks_le {R : ℕ} (S : Finset (ZMod p)) (σ : ZMod p → Fin R) (Bd : ℝ) (hB0 : 0 ≤ Bd)
    (hB : ∀ s t (h f : ZMod p → ℝ), |cross (S.filter (fun x => σ x = s)) (S.filter (fun x => σ x = t)) h f| ≤
      Bd * Real.sqrt (n2 (S.filter (fun x => σ x = s)) h) * Real.sqrt (n2 (S.filter (fun x => σ x = t)) f))
    (f : ZMod p → ℝ) : |Qf S f| ≤ R * Bd * n2 S f := by
  set a : Fin R → ℝ := fun s => Real.sqrt (n2 (S.filter (fun x => σ x = s)) f) with ha
  have hQ : Qf S f = ∑ s, ∑ t, cross (S.filter (fun x => σ x = s)) (S.filter (fun x => σ x = t)) f f := by
    unfold Qf cross
    rw [← Finset.sum_fiberwise S σ]
    refine sum_congr rfl fun s _ => ?_
    have hin : ∀ x, ∑ y ∈ S, f x * f y * χr (x - y) =
        ∑ t, ∑ y ∈ S.filter (fun y => σ y = t), f x * χr (x - y) * f y := fun x => by
      rw [← Finset.sum_fiberwise S σ]
      exact sum_congr rfl fun t _ => sum_congr rfl fun y _ => by ring
    simp_rw [hin]
    exact Finset.sum_comm
  have hn : n2 S f = ∑ s, a s ^ 2 := by
    unfold n2
    rw [← Finset.sum_fiberwise S σ]
    refine sum_congr rfl fun s _ => ?_
    rw [ha]; simp only
    rw [Real.sq_sqrt (n2_nonneg _ _)]; rfl
  rw [hQ, hn]
  calc |∑ s, ∑ t, cross (S.filter (fun x => σ x = s)) (S.filter (fun x => σ x = t)) f f|
      ≤ ∑ s, ∑ t, Bd * a s * a t := by
        refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun s _ => ?_)
        exact le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun t _ => hB s t f f)
    _ = Bd * (∑ s, a s) ^ 2 := by
        rw [sq, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun s _ => by rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
    _ ≤ Bd * (R * ∑ s, a s ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hB0
        have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin R))) (f := a)
        simpa using this
    _ = R * Bd * ∑ s, a s ^ 2 := by ring

lemma χr_mul (a b : ZMod p) : χr (a * b) = χr a * χr b := by
  unfold χr; rw [map_mul]; push_cast; ring

/-- A sum over a set on which ℓ is injective, reindexed by ℓ. -/
lemma sum_reindex (T : Finset (ZMod p)) (ℓ : ZMod p → ℕ) (L : ℕ) (hℓ : ∀ x ∈ T, ℓ x < L) (h : ZMod p → ℝ) (G : ℕ → ℝ) :
    ∑ x ∈ T, h x * G (ℓ x) = ∑ m ∈ range L, (∑ x ∈ T.filter (fun x => ℓ x = m), h x) * G m := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := T) (t := range L) (g := ℓ) (fun x hx => mem_range.2 (hℓ x hx))]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [(mem_filter.1 hx).2]

lemma sq_fiber (T : Finset (ZMod p)) (ℓ : ZMod p → ℕ)
    (hinj : ∀ x ∈ T, ∀ y ∈ T, ℓ x = ℓ y → x = y) (h : ZMod p → ℝ) (m : ℕ) :
    (∑ x ∈ T.filter (fun x => ℓ x = m), h x) ^ 2 = ∑ x ∈ T.filter (fun x => ℓ x = m), h x ^ 2 := by
  rcases (T.filter (fun x => ℓ x = m)).eq_empty_or_nonempty with he | ⟨x0, hx0⟩
  · rw [he]; simp
  · have : T.filter (fun x => ℓ x = m) = {x0} := by
      rw [eq_singleton_iff_unique_mem]
      refine ⟨hx0, fun y hy => ?_⟩
      have h1 := mem_filter.1 hy; have h2 := mem_filter.1 hx0
      exact hinj y h1.1 x0 h2.1 (h1.2.trans h2.2.symm)
    rw [this]; simp

lemma n2_reindex (T : Finset (ZMod p)) (ℓ : ZMod p → ℕ) (L : ℕ) (hℓ : ∀ x ∈ T, ℓ x < L)
    (hinj : ∀ x ∈ T, ∀ y ∈ T, ℓ x = ℓ y → x = y) (h : ZMod p → ℝ) :
    ∑ m ∈ range L, (∑ x ∈ T.filter (fun x => ℓ x = m), h x) ^ 2 = n2 T h := by
  unfold n2
  rw [← Finset.sum_fiberwise_of_maps_to (s := T) (t := range L) (g := ℓ) (fun x hx => mem_range.2 (hℓ x hx))]
  exact sum_congr rfl fun m _ => sq_fiber T ℓ hinj h m

/-- Each block of A_S between two common-step progressions is a Toeplitz block, so its norm is
bounded by the discrete symbol of k ↦ χ(c+k) (Lemma 1). -/
lemma ap_block_le (L N : ℕ) (hN0 : 0 < N) (hLN : 2 * L ≤ N + 1) (hL : L ≤ N) (d : ZMod p) (hd : d ≠ 0)
    (as at' : ZMod p) (T U : Finset (ZMod p)) (ℓ : ZMod p → ℕ)
    (hT : ∀ x ∈ T, ℓ x < L ∧ x = as + d * (ℓ x : ZMod p))
    (hU : ∀ y ∈ U, ℓ y < L ∧ y = at' + d * (ℓ y : ZMod p)) (M : ℝ)
    (HB : ∀ c : ZMod p, ∀ ξ ∈ range N,
      ‖∑ k ∈ Ioo (-(L : ℤ)) L, ((χr (c + (k : ZMod p)) : ℝ) : ℂ) * eN N (k * ξ)‖ ≤ M)
    (h f : ZMod p → ℝ) :
    |cross T U h f| ≤ M * Real.sqrt (n2 T h) * Real.sqrt (n2 U f) := by
  set c : ZMod p := (as - at') * d⁻¹ with hc
  set tt : ℤ → ℝ := fun k => χr d * χr (c + (k : ZMod p)) with htt
  have hinjT : ∀ x ∈ T, ∀ y ∈ T, ℓ x = ℓ y → x = y := fun x hx y hy e => by
    rw [(hT x hx).2, (hT y hy).2, e]
  have hinjU : ∀ x ∈ U, ∀ y ∈ U, ℓ x = ℓ y → x = y := fun x hx y hy e => by
    rw [(hU x hx).2, (hU y hy).2, e]
  set u : ℕ → ℝ := fun m => ∑ x ∈ T.filter (fun x => ℓ x = m), h x with hu
  set v : ℕ → ℝ := fun m => ∑ y ∈ U.filter (fun y => ℓ y = m), f y with hv
  have hentry : ∀ x ∈ T, ∀ y ∈ U, χr (x - y) = tt ((ℓ x : ℤ) - (ℓ y : ℤ)) := by
    intro x hx y hy
    have e : x - y = d * (c + (((ℓ x : ℤ) - (ℓ y : ℤ) : ℤ) : ZMod p)) := by
      have hx2 := (hT x hx).2
      have hy2 := (hU y hy).2
      rw [hc]; push_cast
      rw [mul_add, ← mul_assoc, mul_comm d (as - at'), mul_assoc, mul_inv_cancel₀ hd]
      linear_combination hx2 - hy2
    rw [htt]; simp only; rw [e, χr_mul]
  have hcross : cross T U h f = ∑ i ∈ range L, ∑ j ∈ range L, u i * tt ((i : ℤ) - j) * v j := by
    unfold cross
    have step : ∀ x ∈ T, ∑ z ∈ U, h x * χr (x - z) * f z =
        ∑ j ∈ range L, (h x * tt ((ℓ x : ℤ) - j)) * v j := by
      intro x hx
      rw [show ∑ z ∈ U, h x * χr (x - z) * f z = ∑ z ∈ U, f z * (h x * tt ((ℓ x : ℤ) - (ℓ z : ℤ))) from
        sum_congr rfl fun z hz => by rw [hentry x hx z hz]; ring]
      rw [sum_reindex U ℓ L (fun y hy => (hU y hy).1) f (fun j => h x * tt ((ℓ x : ℤ) - j))]
      exact sum_congr rfl fun j _ => by rw [hv]; ring
    rw [sum_congr rfl step]
    rw [show ∑ x ∈ T, ∑ j ∈ range L, h x * tt ((ℓ x : ℤ) - j) * v j =
        ∑ x ∈ T, h x * (∑ j ∈ range L, tt ((ℓ x : ℤ) - j) * v j) from
      sum_congr rfl fun x _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring]
    rw [sum_reindex T ℓ L (fun x hx => (hT x hx).1) h (fun i => ∑ j ∈ range L, tt ((i : ℤ) - j) * v j)]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [hu]; ring
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (HB 0 0 (mem_range.2 hN0))
  have hsym : ∀ ξ ∈ range N, ‖∑ k ∈ Ioo (-(L : ℤ)) L, ((tt k : ℝ) : ℂ) * eN N (k * ξ)‖ ≤ M := by
    intro ξ hξ
    have : ∑ k ∈ Ioo (-(L : ℤ)) L, ((tt k : ℝ) : ℂ) * eN N (k * ξ) =
        ((χr d : ℝ) : ℂ) * ∑ k ∈ Ioo (-(L : ℤ)) L, ((χr (c + (k : ZMod p)) : ℝ) : ℂ) * eN N (k * ξ) := by
      rw [mul_sum]; exact sum_congr rfl fun k _ => by rw [htt]; push_cast; ring
    rw [this, norm_mul]
    have h1 : ‖((χr d : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_χr_le d
    have h2 := HB c ξ hξ
    nlinarith [norm_nonneg (∑ k ∈ Ioo (-(L : ℤ)) L, ((χr (c + (k : ZMod p)) : ℝ) : ℂ) * eN N (k * ξ))]
  have hT1 := toeplitz_bilin_le N L L hN0 (by omega) hL hL (fun k => ((tt k : ℝ) : ℂ))
    (fun m => ((u m : ℝ) : ℂ)) (fun m => ((v m : ℝ) : ℂ)) M hsym
  have hre : ∑ i ∈ range L, ∑ j ∈ range L, conj ((u i : ℝ) : ℂ) * ((tt ((i : ℤ) - j) : ℝ) : ℂ) * ((v j : ℝ) : ℂ)
      = ((∑ i ∈ range L, ∑ j ∈ range L, u i * tt ((i : ℤ) - j) * v j : ℝ) : ℂ) := by
    push_cast; simp only [Complex.conj_ofReal]
  rw [hre, Complex.norm_real, Real.norm_eq_abs] at hT1
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hT1
  rw [hcross]
  rw [← n2_reindex T ℓ L (fun x hx => (hT x hx).1) hinjT h, ← n2_reindex U ℓ L (fun y hy => (hU y hy).1) hinjU f]
  exact hT1

/-- **Theorem 9 (assembly).** S lies in R progressions a_s + d·[0,L) with a common step d ≠ 0,
L ≤ p, and σ, ℓ record which progression and position each point uses. If the discrete symbols
of k ↦ χ(c+k), |k| < L, are bounded by M at the N-th roots of unity (hypothesis HB; on paper
M = C_δ p^{1/2−η} log³p by completion + Burgess, results_round4.md Lemma 2), and R·M < √p, then
κ₂((Φ_p)_S) ≤ √((1+RM/√p)/(1−RM/√p)). -/
theorem theorem9_condLE (h4 : p % 4 = 1) (L N : ℕ) (hN0 : 0 < N) (hLN : 2 * L ≤ N + 1) (hL : L ≤ N)
    (d : ZMod p) (hd : d ≠ 0) {R : ℕ} (a : Fin R → ZMod p) (S : Finset (ZMod p))
    (σ : ZMod p → Fin R) (ℓ : ZMod p → ℕ)
    (hS : ∀ x ∈ S, ℓ x < L ∧ x = a (σ x) + d * (ℓ x : ZMod p)) (M : ℝ)
    (HB : ∀ c : ZMod p, ∀ ξ ∈ range N,
      ‖∑ k ∈ Ioo (-(L : ℤ)) L, ((χr (c + (k : ZMod p)) : ℝ) : ℂ) * eN N (k * ξ)‖ ≤ M)
    (hΘ : R * M < Real.sqrt p) :
    CondLE (colSub p (S.map Function.Embedding.some))
      (Real.sqrt ((1 + R * M / Real.sqrt p) / (1 - R * M / Real.sqrt p))) := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (HB 0 0 (mem_range.2 hN0))
  have hblk : ∀ s t (h f : ZMod p → ℝ), |cross (S.filter (fun x => σ x = s)) (S.filter (fun x => σ x = t)) h f| ≤
      M * Real.sqrt (n2 (S.filter (fun x => σ x = s)) h) * Real.sqrt (n2 (S.filter (fun x => σ x = t)) f) := by
    intro s t h f
    refine ap_block_le L N hN0 hLN hL d hd (a s) (a t) _ _ ℓ ?_ ?_ M HB h f
    · intro x hx; have hx' := mem_filter.1 hx; have := hS x hx'.1; rw [hx'.2] at this; exact this
    · intro x hx; have hx' := mem_filter.1 hx; have := hS x hx'.1; rw [hx'.2] at this; exact this
  have hR : (0 : ℝ) ≤ R * M := mul_nonneg (Nat.cast_nonneg _) hM0
  exact condLE_of_real_form h4 S (R * M) hR hΘ fun f => by
    have := Qf_blocks_le S σ M hM0 hblk f; linarith

end Blocks

end PaleyFrame
