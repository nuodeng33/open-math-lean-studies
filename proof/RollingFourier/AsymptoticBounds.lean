module

public import RollingFourier.EndToEndHelpers
public import RollingFourier.SecondTermFourier
public import TerminalTree.Main
public import Connections.SecondTermInputs

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset Filter Asymptotics Real OriginalOuter OriginalIndex ActivationBudget
open MultiplicationBudget.SecondTerm MultiplicationBudget.AlgebraicBoundary
noncomputable section

/-- Elementary `log x ≤ x^α / α` bound via `Real.log_le_sub_one_of_pos`. -/
lemma log_le_rpow_div (x α : ℝ) (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1
  have h2 : α * Real.log x ≤ x ^ α := by linarith
  exact (le_div_iff₀' hα).2 h2

lemma log2_le_rpow (x α : ℝ) (hx : 0 < x) (hα : 0 < α) :
    Real.log x / Real.log 2 ≤ x ^ α / (α * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := log_le_rpow_div x α hx hα
  rw [← div_div]
  exact div_le_div_of_nonneg_right h1 hlog2.le

/-- `Real.log 2 > 1 / 2` and `Real.log 2 < 1`. -/
lemma log2_bounds : (1 / 2 : ℝ) < Real.log 2 ∧ Real.log 2 < 1 :=
  ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

/-- For `L ≥ 2^(2^22)` and `1 ≤ j ≤ 3 * log_2 L`, `2^28 ≤ L^(1 / (32 * sqrt j))`. -/
lemma asymp_L_pool (L : ℝ) (j : ℕ)
    (hL : (2 : ℝ) ^ (2 ^ 22 : ℕ) ≤ L)
    (hj1 : 1 ≤ j) (hj_ub : (j : ℝ) ≤ 3 * (Real.log L / Real.log 2)) :
    (2 : ℝ) ^ 28 ≤ L ^ (1 / (32 * Real.sqrt (j : ℝ))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hu_ge : ((2 ^ 22 : ℕ) : ℝ) ≤ Real.log L / Real.log 2 := by
    have h1 := Real.log_le_log (by positivity) hL
    rw [Real.log_pow] at h1
    exact (le_div_iff₀ hlog2).2 (by simpa [mul_comm] using h1)
  set u := Real.log L / Real.log 2
  have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu_ge
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
  have hsqrt_le : Real.sqrt (j : ℝ) ≤ Real.sqrt (3 * u) := Real.sqrt_le_sqrt hj_ub
  have hsqrt_pos : 0 < Real.sqrt (j : ℝ) := Real.sqrt_pos.2 hj_pos
  have h28_le : (28 : ℝ) ≤ u / (32 * Real.sqrt (j : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : 28 * (32 * Real.sqrt (j : ℝ)) ≤ 28 * (32 * Real.sqrt (3 * u)) := by gcongr
    have h2 : 28 * (32 * Real.sqrt (3 * u)) ≤ u := by
      have hsq : (28 * (32 * Real.sqrt (3 * u))) ^ 2 ≤ u ^ 2 := by
        have : (28 * (32 * Real.sqrt (3 * u))) ^ 2 = 28 ^ 2 * 32 ^ 2 * (3 * u) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
        rw [this]
        have hu_num : (4194304 : ℝ) ≤ u := by norm_num at hu_ge; exact hu_ge
        nlinarith
      nlinarith [sq_nonneg (u - 28 * (32 * Real.sqrt (3 * u)))]
    exact h1.trans h2
  have hL_eq : L = (2 : ℝ) ^ u := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp only [u]
    rw [mul_div_cancel₀ _ hlog2.ne', Real.exp_log hLpos]
  conv_rhs => rw [hL_eq]
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp : u * (1 / (32 * Real.sqrt (j : ℝ))) = u / (32 * Real.sqrt (j : ℝ)) := by ring
  rw [hexp]
  have h28_cast : ((2 : ℝ) ^ (28 : ℕ)) = (2 : ℝ) ^ (28 : ℝ) := by norm_cast
  rw [h28_cast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h28_le

/-- Canonical `d(L) = ⌈log_2(2^55 * L * log_2 L)⌉₊`: satisfies `hh`, `hd_upper`, `hd_pos`, `hd_log`. -/
def canonD (L : ℝ) : ℕ :=
  ⌈Real.log ((2 : ℝ) ^ 55 * L * (Real.log L / Real.log 2)) / Real.log 2⌉₊

lemma canonD_specs (L : ℝ) (hL : (2 : ℝ) ^ 100 ≤ L) :
    1 ≤ canonD L ∧
    (2 : ℝ) ^ 71 * L * logTwo L ≤ ((2 ^ 16 * 2 ^ canonD L : ℕ) : ℝ) ∧
    ((2 ^ 16 * 2 ^ canonD L : ℕ) : ℝ) ≤ (2 : ℝ) ^ 72 * L * (Real.log L / Real.log 2) ∧
    (canonD L : ℝ) ≤ 3 * (Real.log L / Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hL
  set u := Real.log L / Real.log 2
  have hu_ge : (100 : ℝ) ≤ u := by
    have h1 := Real.log_le_log (by positivity) hL
    rw [Real.log_pow] at h1
    exact (le_div_iff₀ hlog2).2 (by simpa [mul_comm] using h1)
  have hu_pos : 0 < u := by linarith
  set X := (2 : ℝ) ^ 55 * L * u
  have hX_pos : 0 < X := by positivity
  have hX_ge2 : (2 : ℝ) ≤ X := by
    have hL2 : (2 : ℝ) ≤ L := le_trans (by norm_num) hL
    nlinarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 55 by norm_num]
  have hlogX_pos : 1 ≤ Real.log X / Real.log 2 := by
    rw [le_div_iff₀ hlog2, one_mul]
    exact Real.log_le_log (by norm_num) hX_ge2
  have hlogX_nn : 0 ≤ Real.log X / Real.log 2 := by linarith
  have hcanon_eq : canonD L = ⌈Real.log X / Real.log 2⌉₊ := rfl
  have hd_pos : 1 ≤ canonD L := by
    rw [hcanon_eq]
    exact Nat.one_le_iff_ne_zero.2 (by
      intro h0
      have hceil := Nat.le_ceil (Real.log X / Real.log 2)
      rw [h0] at hceil; push_cast at hceil; linarith)
  have hpow_ge : X ≤ (2 : ℝ) ^ canonD L := by
    have h1 : Real.log X / Real.log 2 ≤ (canonD L : ℝ) := by rw [hcanon_eq]; exact Nat.le_ceil _
    have h2 : (2 : ℝ) ^ (Real.log X / Real.log 2) ≤ (2 : ℝ) ^ ((canonD L : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        mul_div_cancel₀ _ hlog2.ne', Real.exp_log hX_pos, Real.rpow_natCast] at h2
    exact h2
  have hpow_le : (2 : ℝ) ^ canonD L ≤ 2 * X := by
    have h1 : (canonD L : ℝ) < Real.log X / Real.log 2 + 1 := by
      rw [hcanon_eq]; exact Nat.ceil_lt_add_one hlogX_nn
    have h2 : (2 : ℝ) ^ ((canonD L : ℝ)) ≤ (2 : ℝ) ^ (Real.log X / Real.log 2 + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h1.le
    rw [Real.rpow_natCast, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        mul_div_cancel₀ _ hlog2.ne', Real.exp_log hX_pos] at h2
    linarith
  have hhh : (2 : ℝ) ^ 71 * L * logTwo L ≤ ((2 ^ 16 * 2 ^ canonD L : ℕ) : ℝ) := by
    have hcast : ((2 ^ 16 * 2 ^ canonD L : ℕ) : ℝ) = (2 : ℝ) ^ 16 * (2 : ℝ) ^ canonD L := by
      push_cast; ring
    rw [hcast]
    have h71 : (2 : ℝ) ^ 71 * L * logTwo L = (2 : ℝ) ^ 16 * X := by
      dsimp only [X, u, logTwo]; ring
    rw [h71]
    exact mul_le_mul_of_nonneg_left hpow_ge (by norm_num)
  have hup : ((2 ^ 16 * 2 ^ canonD L : ℕ) : ℝ) ≤ (2 : ℝ) ^ 72 * L * u := by
    have hcast : ((2 ^ 16 * 2 ^ canonD L : ℕ) : ℝ) = (2 : ℝ) ^ 16 * (2 : ℝ) ^ canonD L := by
      push_cast; ring
    rw [hcast]
    have h72 : (2 : ℝ) ^ 72 * L * u = (2 : ℝ) ^ 16 * (2 * X) := by
      dsimp only [X]; ring
    rw [h72]
    exact mul_le_mul_of_nonneg_left hpow_le (by norm_num)
  have hd_log : (canonD L : ℝ) ≤ 3 * u := by
    have h1 : (canonD L : ℝ) < Real.log X / Real.log 2 + 1 := by
      rw [hcanon_eq]; exact Nat.ceil_lt_add_one hlogX_nn
    have hlogX_eq : Real.log X / Real.log 2 = 55 + u + Real.log u / Real.log 2 := by
      dsimp only [X]
      rw [Real.log_mul (by positivity) hu_pos.ne', Real.log_mul (by positivity) hLpos.ne',
          Real.log_pow]
      push_cast
      rw [add_div, add_div, mul_div_cancel_right₀ _ hlog2.ne']
    have hlogu : Real.log u / Real.log 2 ≤ u := by
      have hsub := Real.log_le_sub_one_of_pos (show 0 < u / 2 by positivity)
      rw [Real.log_div hu_pos.ne' (by norm_num)] at hsub
      have ⟨hl1, hl2⟩ := log2_bounds
      rw [div_le_iff₀ hlog2]
      nlinarith
    linarith
  exact ⟨hd_pos, hhh, hup, hd_log⟩

/-- `SECOND-TERM.md` §1 doubling lemma: given `a = t - v - E / K^2 ≥ 16 * S₀`
and `E = totalCost n - r ≥ ∑ j ∈ range n, loss j`, there exist `s`, `p_cut`, `k`, `l`
satisfying all conditions of `(3)` and at least `s * K / 4` available gates in `[p_cut, k)`. -/
theorem doubling_cut_exists
    (n r : ℕ) (loss : ℕ → ℕ) (S₀ : ℝ)
    (hS₀ : 16 ≤ S₀)
    (hn_large : (2 : ℝ) ^ 256 ≤ (n : ℝ))
    (hr_budget : r + ∑ j ∈ range n, loss j ≤ CutRanks.totalCost n)
    (ha_lo : 16 * S₀ ≤ logTwo n - logTwo (logTwo n) -
      ((CutRanks.totalCost n - r : ℕ) : ℝ) / ((n : ℝ) / logTwo n) ^ 2) :
    let t := logTwo n
    let v := logTwo t
    let K := (n : ℝ) / t
    let E := ((CutRanks.totalCost n - r : ℕ) : ℝ)
    let a := t - v - E / K ^ 2
    ∃ (s : ℝ) (p_cut k l : ℕ),
      S₀ ≤ s ∧ s ≤ t / 8 ∧
      p_cut = n - ⌊s * K⌋₊ ∧
      k = n - ⌊s * K / 2⌋₊ ∧
      k + l = n ∧ p_cut ≤ k ∧
      (7 : ℝ) * n / 8 ≤ (p_cut : ℝ) ∧
      let e_tail := CutRanks.totalCost n - r - ∑ j ∈ range p_cut, loss j
      8 * s ≤ a + (e_tail : ℝ) / K ^ 2 ∧
      a + (e_tail : ℝ) / K ^ 2 ≤ 16 * s ∧
      (e_tail : ℝ) ≤ 16 * s * K ^ 2 ∧
      (s * K / 4 : ℝ) ≤ (((Ico p_cut k).filter (fun i => (loss i : ℝ) ≤ 128 * K)).card : ℝ) := by
  intro t v K E a
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn_large
  have ht_ge : (256 : ℝ) ≤ t := by
    dsimp only [t, logTwo]
    have h1 := Real.log_le_log (by positivity) hn_large
    rw [Real.log_pow] at h1
    exact (le_div_iff₀ hlog2).2 (by simpa [mul_comm] using h1)
  have ht_pos : 0 < t := by linarith
  have hv_nn : 0 ≤ v := by
    dsimp only [v, logTwo]
    exact div_nonneg (Real.log_nonneg (by linarith)) hlog2.le
  have hK_pos : 0 < K := div_pos hn_pos ht_pos
  have hK_ge : (1 : ℝ) ≤ K := by
    dsimp only [K]
    rw [one_le_div ht_pos]
    dsimp only [t, logTwo]
    have h1 := log2_le_rpow (n : ℝ) (1 / 2) hn_pos (by norm_num)
    have ⟨hl1, _⟩ := log2_bounds
    have h2 : (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2 * Real.log 2) ≤ 4 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have : (1 / 4 : ℝ) ≤ 1 / 2 * Real.log 2 := by linarith
      have hsq : 0 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by positivity
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h3 : (4 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      have : (16 : ℝ) ≤ (n : ℝ) := le_trans (by norm_num) hn_large
      have h4 := Real.rpow_le_rpow (by positivity) this (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have h16 : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
        rw [show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    have h4 : 4 * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) := by
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith
    exact h1.trans (h2.trans h4)
  -- Helper: tail sum function
  let tail : ℝ → ℕ := fun s =>
    CutRanks.totalCost n - r - ∑ j ∈ range (n - ⌊s * K⌋₊), loss j
  let F : ℝ → ℝ := fun s => a + (tail s : ℝ) / K ^ 2
  have hF_le_t : ∀ s : ℝ, F s ≤ t := by
    intro s
    dsimp only [F, a, tail, E]
    have hle : (CutRanks.totalCost n - r - ∑ j ∈ range (n - ⌊s * K⌋₊), loss j : ℕ) ≤
        CutRanks.totalCost n - r := Nat.sub_le _ _
    have hleR : ((CutRanks.totalCost n - r - ∑ j ∈ range (n - ⌊s * K⌋₊), loss j : ℕ) : ℝ) ≤
        ((CutRanks.totalCost n - r : ℕ) : ℝ) := by exact_mod_cast hle
    have hdiv : ((CutRanks.totalCost n - r - ∑ j ∈ range (n - ⌊s * K⌋₊), loss j : ℕ) : ℝ) / K ^ 2 ≤
        ((CutRanks.totalCost n - r : ℕ) : ℝ) / K ^ 2 := div_le_div_of_nonneg_right hleR (by positivity)
    linarith
  have hF_mono : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ s₂ → F s₁ ≤ F s₂ := by
    intro s₁ s₂ _ h12
    dsimp only [F, tail]
    have hfl : ⌊s₁ * K⌋₊ ≤ ⌊s₂ * K⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_right h12 hK_pos.le)
    have hsub : n - ⌊s₂ * K⌋₊ ≤ n - ⌊s₁ * K⌋₊ := Nat.sub_le_sub_left hfl n
    have hsum : ∑ j ∈ range (n - ⌊s₂ * K⌋₊), loss j ≤ ∑ j ∈ range (n - ⌊s₁ * K⌋₊), loss j :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hsub)
    have hdiff : CutRanks.totalCost n - r - ∑ j ∈ range (n - ⌊s₁ * K⌋₊), loss j ≤
        CutRanks.totalCost n - r - ∑ j ∈ range (n - ⌊s₂ * K⌋₊), loss j :=
      Nat.sub_le_sub_left hsum _
    have hdiffR : ((CutRanks.totalCost n - r - ∑ j ∈ range (n - ⌊s₁ * K⌋₊), loss j : ℕ) : ℝ) ≤
        ((CutRanks.totalCost n - r - ∑ j ∈ range (n - ⌊s₂ * K⌋₊), loss j : ℕ) : ℝ) := by
      exact_mod_cast hdiff
    have := div_le_div_of_nonneg_right hdiffR (by positivity : (0 : ℝ) ≤ K ^ 2)
    linarith
  have ha_pos : 0 < a := by linarith
  have hexists_m : ∃ m : ℕ, F ((2 : ℝ) ^ m * (a / 16)) ≤ 16 * ((2 : ℝ) ^ m * (a / 16)) := by
    obtain ⟨m, hm⟩ := exists_nat_gt (t / a)
    refine ⟨m, (hF_le_t _).trans ?_⟩
    have h2m : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
    have hta : t < (2 : ℝ) ^ m * a := by
      have h1 := (div_lt_iff₀ ha_pos).1 hm
      nlinarith
    linarith
  classical
  let m₀ := Nat.find hexists_m
  have hm₀_spec : F ((2 : ℝ) ^ m₀ * (a / 16)) ≤ 16 * ((2 : ℝ) ^ m₀ * (a / 16)) :=
    Nat.find_spec hexists_m
  let s : ℝ := (2 : ℝ) ^ m₀ * (a / 16)
  have hs_ge_S₀ : S₀ ≤ s := by
    dsimp only [s]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m₀ := one_le_pow₀ (by norm_num)
    nlinarith
  have hs_pos : 0 < s := by linarith
  have h8s_le : 8 * s ≤ F s := by
    by_cases hm0 : m₀ = 0
    · have hs_eq : s = a / 16 := by dsimp only [s]; rw [hm0]; ring
      rw [hs_eq]
      dsimp only [F]
      have : 0 ≤ (tail (a / 16) : ℝ) / K ^ 2 := by positivity
      linarith
    · have hprev_lt : m₀ - 1 < m₀ := by omega
      have hprev := Nat.find_min hexists_m hprev_lt
      push Not at hprev
      have hs_half : (2 : ℝ) ^ (m₀ - 1) * (a / 16) = s / 2 := by
        dsimp only [s]
        have : m₀ = (m₀ - 1) + 1 := by omega
        conv_rhs => rw [this, pow_succ]
        ring
      rw [hs_half] at hprev
      have hmono := hF_mono (s / 2) s (by linarith) (by linarith)
      linarith
  have hs_le_t8 : s ≤ t / 8 := by
    have := hF_le_t s
    linarith
  let p_cut := n - ⌊s * K⌋₊
  let k := n - ⌊s * K / 2⌋₊
  let l := n - k
  have hsK_pos : 0 < s * K := mul_pos hs_pos hK_pos
  have hfl_half : ⌊s * K / 2⌋₊ ≤ ⌊s * K⌋₊ := Nat.floor_mono (by linarith)
  have hsK_le_n8 : s * K ≤ (n : ℝ) / 8 := by
    dsimp only [K]
    have : s * ((n : ℝ) / t) = (s / t) * (n : ℝ) := by ring
    rw [this]
    have hst : s / t ≤ 1 / 8 := (div_le_iff₀ ht_pos).2 (by linarith)
    nlinarith
  have hfl_le_n : ⌊s * K⌋₊ ≤ n := by
    have h1 : (⌊s * K⌋₊ : ℝ) ≤ (n : ℝ) :=
      (Nat.floor_le hsK_pos.le).trans (by linarith)
    exact_mod_cast h1
  have hpk : p_cut ≤ k := Nat.sub_le_sub_left hfl_half n
  have hkn : k ≤ n := Nat.sub_le n _
  have hkl : k + l = n := by dsimp only [l]; omega
  have hp_ge : (7 : ℝ) * n / 8 ≤ (p_cut : ℝ) := by
    dsimp only [p_cut]
    rw [Nat.cast_sub hfl_le_n]
    have hflR : (⌊s * K⌋₊ : ℝ) ≤ (n : ℝ) / 8 := (Nat.floor_le hsK_pos.le).trans hsK_le_n8
    linarith
  have hm₀_s : F s ≤ 16 * s := hm₀_spec
  have he_tail_le : (tail s : ℝ) ≤ 16 * s * K ^ 2 := by
    have h1 : (tail s : ℝ) / K ^ 2 ≤ 16 * s := by
      dsimp only [F] at hm₀_s; linarith
    exact (div_le_iff₀ (by positivity)).1 h1
  have hU_card : (s * K / 4 : ℝ) ≤
      (((Ico p_cut k).filter (fun i => (loss i : ℝ) ≤ 128 * K)).card : ℝ) := by
    let bad := (Ico p_cut k).filter (fun i => ¬ (loss i : ℝ) ≤ 128 * K)
    let good := (Ico p_cut k).filter (fun i => (loss i : ℝ) ≤ 128 * K)
    have hpart : good.card + bad.card = (Ico p_cut k).card :=
      Finset.card_filter_add_card_filter_not _
    have hbad_sum : (bad.card : ℝ) * (128 * K) ≤ (tail s : ℝ) := by
      have h1 : (bad.card : ℝ) * (128 * K) ≤ ∑ i ∈ bad, (loss i : ℝ) := by
        calc (bad.card : ℝ) * (128 * K) = ∑ _i ∈ bad, (128 * K) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ bad, (loss i : ℝ) := Finset.sum_le_sum (fun i hi => by
              have := (Finset.mem_filter.1 hi).2; linarith)
      have h2 : ∑ i ∈ bad, loss i ≤ ∑ i ∈ Ico p_cut n, loss i :=
        Finset.sum_le_sum_of_subset (fun i hi => by
          have hi' := Finset.mem_Ico.1 (Finset.mem_filter.1 hi).1
          exact Finset.mem_Ico.2 ⟨hi'.1, hi'.2.trans_le hkn⟩)
      have h3 : ∑ i ∈ Ico p_cut n, loss i ≤ tail s := by
        have hsplit : ∑ j ∈ range p_cut, loss j + ∑ j ∈ Ico p_cut n, loss j = ∑ j ∈ range n, loss j := by
          rw [← Finset.sum_union (Finset.disjoint_left.2 (fun x hx1 hx2 => by
            have := Finset.mem_range.1 hx1; have := (Finset.mem_Ico.1 hx2).1; omega))]
          congr 1; ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
          have : p_cut ≤ n := Nat.sub_le n _
          omega
        change ∑ i ∈ Ico p_cut n, loss i ≤ CutRanks.totalCost n - r - ∑ j ∈ range p_cut, loss j
        omega
      exact h1.trans (by exact_mod_cast h2.trans h3)
    have hbad_le : (bad.card : ℝ) ≤ s * K / 8 := by
      have : (bad.card : ℝ) * (128 * K) ≤ 16 * s * K ^ 2 := hbad_sum.trans he_tail_le
      nlinarith
    have hIco_card : (Ico p_cut k).card = ⌊s * K⌋₊ - ⌊s * K / 2⌋₊ := by
      rw [Nat.card_Ico]
      dsimp only [p_cut, k]
      omega
    have hIco_ge : s * K / 2 - 1 ≤ ((Ico p_cut k).card : ℝ) := by
      rw [hIco_card, Nat.cast_sub hfl_half]
      have h1 : s * K - 1 < (⌊s * K⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (s * K)]
      have h2 : (⌊s * K / 2⌋₊ : ℝ) ≤ s * K / 2 := Nat.floor_le (by positivity)
      linarith
    have hsK_ge : 8 ≤ s * K := by nlinarith
    have hpartR : (good.card : ℝ) + (bad.card : ℝ) = ((Ico p_cut k).card : ℝ) := by exact_mod_cast hpart
    linarith
  exact ⟨s, p_cut, k, l, hs_ge_S₀, hs_le_t8, rfl, rfl, hkl, hpk, hp_ge,
    h8s_le, hm₀_s, he_tail_le, hU_card⟩

end
end MultiplicationBudget.RollingFourier
