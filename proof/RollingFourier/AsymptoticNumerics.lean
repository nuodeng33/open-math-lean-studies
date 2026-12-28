module

public import RollingFourier.AsymptoticBounds
public import RollingFourier.GlobalExponent
public import RollingFourier.TerminalRetained

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset MeasureTheory Set Filter Real OriginalOuter OriginalIndex WeightedSinc DiscreteFourier
open ActivationBudget ActivationPartition
noncomputable section

/-- Integral form of `preparation_fourier_endpoint` (needed directly by `rolling_terminal_obstruction`). -/
theorem preparation_fourier_integral {G : ℕ → Finset ℕ} {d : ℕ → ℕ} {g : ℕ} {p : Law}
    (trace : PreparationTrace (originalMixtures G) d g p) (h : ℕ)
    (L : ℕ → ℝ) (n : ℝ)
    (hd : (↑(indices g) : Set ℕ).PairwiseDisjoint G)
    (hn : 16 ≤ n) (hP : n / 2 ≤ ((sourceUnionOne g G).card : ℝ))
    (hpos : ∀ z ∈ sourceUnionOne g G, 0 < z)
    (hbase : 2 ≤ L g)
    (hscale : ∀ i, 1 ≤ i → i < g → (3 / 2 : ℝ) * L (i + 1) ≤ L i)
    (hsize : ∀ i ∈ indices g, L i * (n / logTwo n) / 2 ≤ ((G i).card : ℝ) ∧
      ((G i).card : ℝ) ≤ 2 * L i * (n / logTwo n))
    (hh : ∀ i ∈ indices g, (2 : ℝ) ^ 71 * L i * logTwo (L i) ≤ ((2 * h * 2 ^ (d i) : ℕ) : ℝ))
    (hG : ∀ i ∈ indices g, 0 < (G i).card) :
    (∫ t in Icc (0 : ℝ) 1, ‖WeightedSinc.fourier p.w p.x t‖ ^ (2 * h)) ≤
      trace.tree.price h * ((2 : ℝ) ^ 62 * (logTwo n / (sourceUnionOne g G).card) *
        (2 : ℝ) ^ (-target (sourceUnionOne g G) (logTwo n)) + trace.tree.error h) := by
  have hstart : jointIntegral (p.repeat h) Law.one =
      ∫ t in Icc (0 : ℝ) 1, ‖WeightedSinc.fourier p.w p.x t‖ ^ (2 * h) := by
    rw [joint_repeat]
    simp only [Law.phi_one, norm_one, one_pow, mul_one]
    rfl
  have hsrc : jointIntegral (trace.tree.folded h) Law.one =
      ∫ t in Icc (0 : ℝ) 1, sharedProductOne g G (fun i => ((2 * h * 2 ^ (d i) : ℕ) : ℝ)) t := by
    simp only [jointIntegral, Law.phi_one, norm_one, one_pow, mul_one,
      preparation_original_source trace h _ hG]
  have H := weighted_fourier_one g G L (fun i => ((2 * h * 2 ^ (d i) : ℕ) : ℝ)) n
    hd hn hP hpos hbase hscale hsize hh
  rw [← hsrc] at H
  rw [← hstart]
  exact (trace.tree.expand h Law.one).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left H _) (zero_le_one.trans (trace.tree.one_le_price h)))

/-- Integral form of `rolling_fourier_H_convolution` (`H = 2^16 = 2^(15+1)`). -/
theorem rolling_fourier_H_integral
    {G : ℕ → Finset ℕ} {d : ℕ → ℕ} {g : ℕ} {p : Law}
    (trace : PreparationTrace (originalMixtures G) d g p)
    (L : ℕ → ℝ) (n : ℝ)
    (hd : (↑(indices g) : Set ℕ).PairwiseDisjoint G)
    (hn : 16 ≤ n) (hP : n / 2 ≤ ((sourceUnionOne g G).card : ℝ))
    (hpos : ∀ z ∈ sourceUnionOne g G, 0 < z)
    (hbase : 2 ≤ L g)
    (hscale : ∀ i, 1 ≤ i → i < g → (3 / 2 : ℝ) * L (i + 1) ≤ L i)
    (hsize : ∀ i ∈ indices g, L i * (n / logTwo n) / 2 ≤ ((G i).card : ℝ) ∧
      ((G i).card : ℝ) ≤ 2 * L i * (n / logTwo n))
    (hh : ∀ i ∈ indices g, (2 : ℝ) ^ 71 * L i * logTwo (L i) ≤ ((2 ^ 16 * 2 ^ (d i) : ℕ) : ℝ))
    (hG : ∀ i ∈ indices g, 0 < (G i).card)
    (R η : ℝ) (_hR : 0 ≤ R) (_hη : 0 ≤ η)
    (hcount : ((trace.tree.rows (2 ^ 15)).length : ℝ) ≤ n ^ 4 / 2)
    (herror : ∀ r ∈ trace.tree.rows (2 ^ 15), r.err ≤ 2 * n ^ (-12 : ℝ))
    (hrej_sum : (∑ i : Fin (trace.tree.rows (2 ^ 15)).length,
      (((trace.tree.rows (2 ^ 15))[i.val]).exponent : ℝ) *
        ((trace.tree.rows (2 ^ 15))[i.val]).eps) +
      (∑ i : Fin (trace.tree.rows (2 ^ 15)).length,
        (((trace.tree.rows (2 ^ 15))[i.val]).exponent : ℝ) *
          ((trace.tree.rows (2 ^ 15))[i.val]).rel) ≤ η * (R + 1) * Real.log 2) :
    (∫ t in Icc (0 : ℝ) 1, ‖WeightedSinc.fourier p.w p.x t‖ ^ (2 ^ (15 + 1) : ℕ)) ≤
      (2 : ℝ) ^ (η * (R + 1)) *
        ((2 : ℝ) ^ 62 * (logTwo n / (sourceUnionOne g G).card) *
          (2 : ℝ) ^ (-target (sourceUnionOne g G) (logTwo n)) + n ^ (-8 : ℝ)) := by
  have h2h : 2 * (2 ^ 15 : ℕ) = 2 ^ (15 + 1) := by norm_num
  have hh' : ∀ i ∈ indices g, (2 : ℝ) ^ 71 * L i * logTwo (L i) ≤
      ((2 * 2 ^ 15 * 2 ^ (d i) : ℕ) : ℝ) := by
    intro i hi
    simpa [show 2 * 2 ^ 15 = 2 ^ 16 by norm_num] using hh i hi
  have hmain := preparation_fourier_integral trace (2 ^ 15) L n hd hn hP hpos hbase hscale hsize hh' hG
  rw [h2h] at hmain
  have hlinear : trace.tree.linearPrice (2 ^ 15) ≤ (η * (R + 1)) * Real.log 2 := by
    rw [trace.tree.linearPrice_rows (2 ^ 15)]
    exact hrej_sum
  have hBnonneg : 0 ≤ (2 : ℝ) ^ 62 * (logTwo n / (sourceUnionOne g G).card) *
      (2 : ℝ) ^ (-target (sourceUnionOne g G) (logTwo n)) := by
    have hlogn : 0 ≤ logTwo n := by
      unfold logTwo
      exact div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by norm_num))
    positivity
  exact tree_normalized_total trace.tree (2 ^ 15) n _ (η * (R + 1)) _
    (by linarith) hBnonneg hcount herror hlinear hmain

/-- `logTwo n ≤ n^α / (α * log 2)` helper for `n > 0`, `α > 0`. -/
lemma logTwo_le_rpow (n α : ℝ) (hn : 0 < n) (hα : 0 < α) :
    logTwo n ≤ n ^ α / (α * Real.log 2) :=
  log2_le_rpow n α hn hα

private lemma two_pow_le_two_pow (a b : ℕ) (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  pow_le_pow_right₀ (by norm_num) h

private lemma linear_le_two_rpow (x : ℝ) (hx : 0 ≤ x) : x ≤ (2 : ℝ) ^ x := by
  have ⟨hl1, _⟩ := log2_bounds
  have h2 : (2 : ℝ) ^ x = Real.exp (Real.log 2 * x) := Real.rpow_def_of_pos (by norm_num) x
  rw [h2, mul_comm (Real.log 2) x]
  set y : ℝ := x * Real.log 2
  have hy : 0 ≤ y := by positivity
  have h3 : (1 / 2 : ℝ) * x ≤ y := by nlinarith
  have hsum := Real.sum_le_exp_of_nonneg hy 3
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  nlinarith


private lemma term_reserve_excess (n k l e_tail a_t : ℕ) (t K s : ℝ)
    (ht_ge : (10000 : ℝ) ≤ t) (hs_pos : 0 < s) (hK_pos : 0 < K)
    (hK_eq : K = (n : ℝ) / t) (hs_le : s ≤ t / 8)
    (hkl : k + l = n) (hk_eq : k = n - ⌊s * K / 2⌋₊)
    (he_le : (e_tail : ℝ) ≤ 16 * s * K ^ 2)
    (ha_ge : K * s ^ (7 / 10 : ℝ) / 5 ≤ (a_t : ℝ))
    (ha_le : (a_t : ℝ) ≤ K * s ^ (7 / 10 : ℝ) / 2)
    (hs_3_10 : 8 * (16 : ℝ) ^ 17 ≤ s ^ (3 / 10 : ℝ))
    (hs_4_10 : 17 * 16 * 25 < s ^ (4 / 10 : ℝ))
    (hs_7_10_ge1000 : (1000 : ℝ) ≤ s ^ (7 / 10 : ℝ))
    (hK_ge100 : (100 : ℝ) ≤ K) :
    (k + 2) * a_t + e_tail ≤ (k + 2) * (2 * l + 1) ∧ 17 * e_tail < a_t ^ 2 := by
  have ht_pos : 0 < t := by linarith
  have hn_eq : (n : ℝ) = t * K := by rw [hK_eq]; field_simp [ht_pos.ne']
  have hn_pos : (0 : ℝ) < (n : ℝ) := by rw [hn_eq]; positivity
  have hreserve : (k + 2) * a_t + e_tail ≤ (k + 2) * (2 * l + 1) := by
    have h1 : (((k + 2) * a_t + e_tail : ℕ) : ℝ) ≤ (((k + 2) * (2 * l + 1) : ℕ) : ℝ) := by
      push_cast
      have hsK_le_n8 : s * K ≤ (n : ℝ) / 8 := by
        rw [hn_eq]; nlinarith
      have hfl_le_n : ⌊s * K / 2⌋₊ ≤ n := by
        have : (⌊s * K / 2⌋₊ : ℝ) ≤ (n : ℝ) := (Nat.floor_le (by positivity)).trans (by linarith)
        exact_mod_cast this
      have hl_eq : l = ⌊s * K / 2⌋₊ := by omega
      have hl_ge : s * K / 2 - 1 ≤ (l : ℝ) := by
        rw [hl_eq]; linarith [Nat.lt_floor_add_one (s * K / 2)]
      have h2l1_ge : s * K - 1 ≤ 2 * (l : ℝ) + 1 := by linarith
      have hk_ge : (3 : ℝ) * (n : ℝ) / 4 ≤ (k : ℝ) + 2 := by
        rw [hk_eq, Nat.cast_sub hfl_le_n]
        have : (⌊s * K / 2⌋₊ : ℝ) ≤ s * K / 2 := Nat.floor_le (by positivity)
        linarith
      have hsplit : s = s ^ (7 / 10 : ℝ) * s ^ (3 / 10 : ℝ) := by
        rw [← Real.rpow_add hs_pos]; norm_num
      have hsK_eq : s * K = s ^ (3 / 10 : ℝ) * (K * s ^ (7 / 10 : ℝ)) := by
        conv_lhs => rw [hsplit]
        ring
      have hks_ge2 : (2 : ℝ) ≤ K * s ^ (7 / 10 : ℝ) := by nlinarith
      have hconst4 : (4 : ℝ) ≤ s ^ (3 / 10 : ℝ) := le_trans (by norm_num) hs_3_10
      have hsK_ge4 : (4 : ℝ) ≤ s * K := by rw [hsK_eq]; nlinarith
      have ha_le_l : (a_t : ℝ) ≤ (2 * (l : ℝ) + 1) / 2 := by
        have h2 : K * s ^ (7 / 10 : ℝ) / 2 ≤ (s * K - 1) / 2 := by rw [hsK_eq]; nlinarith
        linarith
      have he_le_half : (e_tail : ℝ) ≤ ((k : ℝ) + 2) * ((2 * (l : ℝ) + 1) / 2) := by
        have h1 : 16 * s * K ^ 2 ≤ ((3 : ℝ) * (n : ℝ) / 4) * ((s * K - 1) / 2) := by
          rw [hn_eq]
          have hstep : (3 * (t * K) / 4) * ((s * K / 2) / 2) ≤ (3 * (t * K) / 4) * ((s * K - 1) / 2) := by
            gcongr; linarith
          refine le_trans ?_ hstep
          have : (3 * (t * K) / 4) * ((s * K / 2) / 2) = (3 * t / 16) * (s * K ^ 2) := by ring
          rw [this]
          have : (16 : ℝ) ≤ 3 * t / 16 := by linarith
          nlinarith [mul_pos hs_pos (sq_pos_of_pos hK_pos)]
        have h2 : ((3 : ℝ) * (n : ℝ) / 4) * ((s * K - 1) / 2) ≤ ((k : ℝ) + 2) * ((2 * (l : ℝ) + 1) / 2) := by
          have hpos_sk : 0 ≤ (s * K - 1) / 2 := by linarith
          gcongr
        exact he_le.trans (h1.trans h2)
      nlinarith
    exact_mod_cast h1
  have hexcess : 17 * e_tail < a_t ^ 2 := by
    have h1 : ((17 * e_tail : ℕ) : ℝ) < ((a_t ^ 2 : ℕ) : ℝ) := by
      push_cast
      have ha2 : (K * s ^ (7 / 10 : ℝ) / 5) ^ 2 ≤ (a_t : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) ha_ge 2
      have hsq : (K * s ^ (7 / 10 : ℝ) / 5) ^ 2 = K ^ 2 * s ^ (14 / 10 : ℝ) / 25 := by
        rw [div_pow, mul_pow, ← Real.rpow_natCast (s ^ (7 / 10 : ℝ)), ← Real.rpow_mul hs_pos.le]
        norm_num
      have hsplit : s ^ (14 / 10 : ℝ) = s * s ^ (4 / 10 : ℝ) := by
        calc s ^ (14 / 10 : ℝ)
            = s ^ ((1 : ℝ) + 4 / 10) := by norm_num
          _ = s ^ (1 : ℝ) * s ^ (4 / 10 : ℝ) := Real.rpow_add hs_pos _ _
          _ = s * s ^ (4 / 10 : ℝ) := by rw [Real.rpow_one]
      rw [hsq, hsplit] at ha2
      have hpos_sK2 : 0 < s * K ^ 2 := mul_pos hs_pos (sq_pos_of_pos hK_pos)
      nlinarith
    exact_mod_cast h1
  exact ⟨hreserve, hexcess⟩

set_option maxHeartbeats 1200000 in
/-- Asymptotic instantiation of ALL numeric parameters for `rolling_terminal_obstruction`
with `d = 15` (`2^(15+1) = 2^16 = H`). Works uniformly for all `n ≥ N₀` and `s ≥ S₀`
with `s ≤ logTwo n / 8`. -/
private theorem asymp_terminal_params_aux (c : ℝ) (hc_pos : 1 ≤ c) :
    ∃ (N₀ S₀ : ℝ), (2 : ℝ) ^ 256 ≤ N₀ ∧ (2 : ℝ) ^ 120 ≤ S₀ ∧
      ∀ (n r k l e_tail U_card : ℕ) (s L_g : ℝ),
        N₀ ≤ (n : ℝ) → S₀ ≤ s → s ≤ logTwo n / 8 →
        r ≤ CutRanks.totalCost n →
        k + l = n →
        k = n - ⌊s * ((n : ℝ) / logTwo n) / 2⌋₊ →
        (e_tail : ℝ) ≤ 16 * s * ((n : ℝ) / logTwo n) ^ 2 →
        s * ((n : ℝ) / logTwo n) / 4 ≤ (U_card : ℝ) →
        s / 128 ≤ L_g →
        let t := logTwo n
        let K := (n : ℝ) / t
        let ρ := (2 : ℝ) ^ (-2 * t - 3 * s)
        let p := 1 / (K * L_g ^ (9 / 10 : ℝ))
        let f := ⌈128 * K⌉₊
        ∃ (h_t m_t u_t a_t : ℕ) (b_t w_t : ℝ),
          ((16 ^ (15 + 2) * m_t : ℕ) : ℝ) * p ≤ 1 / 4 ∧
          f ≤ m_t ∧
          2 * (16 ^ (15 + 2) * m_t) ≤ U_card ∧
          TerminalTree.Economy 15 (16 * (16 * m_t)) u_t w_t ∧
          TerminalTests.Ready (k + l) r h_t m_t u_t ρ b_t w_t c ∧
          2 * a_t ≤ m_t ∧
          2048 * h_t ^ 4 * (3 * h_t ^ 2) ≤ a_t ∧
          (k + 2) * a_t + e_tail ≤ (k + 2) * (2 * l + 1) ∧
          17 * e_tail < a_t ^ 2 := by
  refine ⟨(2 : ℝ) ^ (10000 : ℕ), max ((2 : ℝ) ^ (450 : ℕ)) (64 * c ^ 2 + 16),
    two_pow_le_two_pow 256 10000 (by omega),
    le_trans (two_pow_le_two_pow 120 450 (by omega)) (le_max_left _ _), ?_⟩
  intro n r k l e_tail U_card s L_g hn_ge hs_ge hs_le hr_le hkl hk_eq he_le hU_ge hLg_ge t K ρ p f
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ⟨hl1, _⟩ := log2_bounds
  have ht_ge : (10000 : ℝ) ≤ t := by
    dsimp only [t, logTwo]
    have h1 := Real.log_le_log (by positivity) hn_ge
    rw [Real.log_pow] at h1
    exact (le_div_iff₀ hlog2).2 (by simpa [mul_comm] using h1)
  have hn_1_32_big : (2 : ℝ) ^ (60 : ℕ) ≤ (n : ℝ) ^ (1 / 32 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hn_ge (by norm_num : (0 : ℝ) ≤ 1 / 32)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
    refine le_trans ?_ h1
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hn_ge10 : (10 : ℝ) ≤ (n : ℝ) :=
    (show (10 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) by norm_num).trans
      ((two_pow_le_two_pow 4 10000 (by omega)).trans hn_ge)
  have hs_2_450 : (2 : ℝ) ^ (450 : ℕ) ≤ s := le_trans (le_max_left _ _) hs_ge
  have hs_c : 64 * c ^ 2 + 16 ≤ s := le_trans (le_max_right _ _) hs_ge
  have hs_ge1000 : (1000 : ℝ) ≤ s :=
    (show (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) by norm_num).trans
      ((two_pow_le_two_pow 10 450 (by omega)).trans hs_2_450)
  have hs_1_10 : (2 : ℝ) ^ (45 : ℕ) ≤ s ^ (1 / 10 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hs_2_450 (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
    have h45 : ((450 : ℕ) : ℝ) * (1 / 10 : ℝ) = ((45 : ℕ) : ℝ) := by norm_num
    rw [h45, Real.rpow_natCast] at h1
    exact h1
  clear hn_ge hs_ge hs_2_450
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hs_pos : 0 < s := by linarith
  have ht_pos : 0 < t := by linarith
  have hK_pos : 0 < K := div_pos hn_pos ht_pos
  have hLg_pos : 0 < L_g := by linarith
  have ht_le_n16 : t ≤ 32 * (n : ℝ) ^ (1 / 16 : ℝ) := by
    have h1 := logTwo_le_rpow (n : ℝ) (1 / 16) hn_pos (by norm_num)
    have h2 : (1 / 32 : ℝ) ≤ (1 / 16 : ℝ) * Real.log 2 := by linarith
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.rpow_pos_of_pos hn_pos (1 / 16 : ℝ)]
  have hn_1_16 : (2 : ℝ) ^ (60 : ℕ) ≤ (n : ℝ) ^ (1 / 16 : ℝ) :=
    hn_1_32_big.trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
  have hK_ge_n1516 : (n : ℝ) ^ (15 / 16 : ℝ) / 32 ≤ K := by
    dsimp only [K]
    rw [div_le_div_iff₀ (by norm_num) ht_pos]
    have hmul : (n : ℝ) ^ (15 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have := mul_le_mul_of_nonneg_left ht_le_n16 (Real.rpow_nonneg hn_pos.le (15 / 16 : ℝ))
    linarith
  have hK_ge100 : (100 : ℝ) ≤ K := by
    have h1 : (n : ℝ) ^ (1 / 16 : ℝ) ≤ (n : ℝ) ^ (15 / 16 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    have h2 : (3200 : ℝ) ≤ (2 : ℝ) ^ (60 : ℕ) := by norm_num
    linarith only [hK_ge_n1516, h1, hn_1_16, h2]
  -- Choose parameters
  let h_t : ℕ := ⌈t⌉₊
  let u_t : ℕ := 8 * h_t ^ 2
  let m_t : ℕ := ⌊K * s ^ (7 / 10 : ℝ)⌋₊
  let a_t : ℕ := m_t / 2
  let b_t : ℝ := 2 * (2 : ℝ) ^ (-3 * s)
  let w_t : ℝ := (n : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (3 * s / 8)
  -- Powers of s^(1/10) ≥ 2^45
  have hs_2_10 : (16 : ℝ) ^ 17 * 512 ≤ s ^ (2 / 10 : ℝ) := by
    have h1 : s ^ (2 / 10 : ℝ) = (s ^ (1 / 10 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]; norm_num
    rw [h1]
    have h2 : (16 : ℝ) ^ 17 * 512 ≤ ((2 : ℝ) ^ (45 : ℕ)) ^ 2 := by norm_num
    exact h2.trans (pow_le_pow_left₀ (by positivity) hs_1_10 2)
  have hs_3_10 : 8 * (16 : ℝ) ^ 17 ≤ s ^ (3 / 10 : ℝ) := by
    have h1 : s ^ (3 / 10 : ℝ) = (s ^ (1 / 10 : ℝ)) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]; norm_num
    rw [h1]
    have h2 : 8 * (16 : ℝ) ^ 17 ≤ ((2 : ℝ) ^ (45 : ℕ)) ^ 3 := by norm_num
    exact h2.trans (pow_le_pow_left₀ (by positivity) hs_1_10 3)
  have hs_4_10 : 17 * 16 * 25 < s ^ (4 / 10 : ℝ) := by
    have h1 : s ^ (4 / 10 : ℝ) = (s ^ (1 / 10 : ℝ)) ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]; norm_num
    rw [h1]
    have h2 : (17 * 16 * 25 : ℝ) < ((2 : ℝ) ^ (45 : ℕ)) ^ 4 := by norm_num
    exact h2.trans_le (pow_le_pow_left₀ (by positivity) hs_1_10 4)
  have hs_7_10_ge1000 : (1000 : ℝ) ≤ s ^ (7 / 10 : ℝ) := by
    have h1 : s ^ (7 / 10 : ℝ) = (s ^ (1 / 10 : ℝ)) ^ 7 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]; norm_num
    rw [h1]
    have h2 : (1000 : ℝ) ≤ ((2 : ℝ) ^ (45 : ℕ)) ^ 7 := by norm_num
    exact h2.trans (pow_le_pow_left₀ (by positivity) hs_1_10 7)
  clear hs_1_10
  have hm_le : (m_t : ℝ) ≤ K * s ^ (7 / 10 : ℝ) := Nat.floor_le (by positivity)
  have hm_ge : K * s ^ (7 / 10 : ℝ) / 2 ≤ (m_t : ℝ) := by
    have h1 : K * s ^ (7 / 10 : ℝ) - 1 < (m_t : ℝ) := by
      linarith [Nat.lt_floor_add_one (K * s ^ (7 / 10 : ℝ))]
    have h2 : (2 : ℝ) ≤ K * s ^ (7 / 10 : ℝ) := by nlinarith
    linarith
  have hm_pos : 0 < m_t := by
    have h2 : (2 : ℝ) ≤ K * s ^ (7 / 10 : ℝ) := by nlinarith
    have : (1 : ℝ) ≤ (m_t : ℝ) := by linarith
    exact_mod_cast (by linarith : (0 : ℝ) < (m_t : ℝ))
  have ha_ge : K * s ^ (7 / 10 : ℝ) / 5 ≤ (a_t : ℝ) := by
    have h1 : (m_t : ℝ) / 2 - 1 ≤ (a_t : ℝ) := by
      dsimp only [a_t]
      have hdiv : m_t ≤ 2 * (m_t / 2) + 1 := by omega
      have hdivR : (m_t : ℝ) ≤ 2 * ((m_t / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hdiv
      linarith
    have h2 : (20 : ℝ) ≤ K * s ^ (7 / 10 : ℝ) := by nlinarith
    linarith
  have ha_le : (a_t : ℝ) ≤ K * s ^ (7 / 10 : ℝ) / 2 := by
    have h1 : 2 * a_t ≤ m_t := Nat.mul_div_le m_t 2
    have h1R : 2 * (a_t : ℝ) ≤ (m_t : ℝ) := by exact_mod_cast h1
    linarith
  have hh_ge3 : 3 ≤ h_t := by
    have h1 : (3 : ℝ) ≤ (h_t : ℝ) := (by linarith : (3 : ℝ) ≤ t).trans (Nat.le_ceil t)
    exact_mod_cast h1
  have hh_le : (h_t : ℝ) ≤ t + 1 := (Nat.ceil_lt_add_one ht_pos.le).le
  have hh_le2t : (h_t : ℝ) ≤ 2 * t := by linarith
  have hn_eq_2t : (n : ℝ) = (2 : ℝ) ^ t := by
    dsimp only [t, logTwo]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        mul_div_cancel₀ _ hlog2.ne', Real.exp_log hn_pos]
  -- 1. small: (16^17 * m_t) * p ≤ 1/4
  have hsmall : ((16 ^ (15 + 2) * m_t : ℕ) : ℝ) * p ≤ 1 / 4 := by
    dsimp only [p]
    have hLg910 : (s / 128) ^ (9 / 10 : ℝ) ≤ L_g ^ (9 / 10 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hLg_ge (by norm_num)
    have h128 : (s / 128) ^ (9 / 10 : ℝ) = s ^ (9 / 10 : ℝ) / (128 : ℝ) ^ (9 / 10 : ℝ) :=
      Real.div_rpow hs_pos.le (by norm_num) (9 / 10 : ℝ)
    have h128_le : (128 : ℝ) ^ (9 / 10 : ℝ) ≤ 128 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 128) (by norm_num : (9 / 10 : ℝ) ≤ 1)
      simpa using this
    have hLg_lb : s ^ (9 / 10 : ℝ) / 128 ≤ L_g ^ (9 / 10 : ℝ) := by
      rw [h128] at hLg910
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) h128_le).trans hLg910
    have hsplit : s ^ (9 / 10 : ℝ) = s ^ (7 / 10 : ℝ) * s ^ (2 / 10 : ℝ) := by
      rw [← Real.rpow_add hs_pos]; norm_num
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one_div, div_le_iff₀ (by positivity)]
    have h1 : (16 : ℝ) ^ (15 + 2) * (m_t : ℝ) ≤ (16 : ℝ) ^ 17 * (K * s ^ (7 / 10 : ℝ)) := by
      gcongr
    have hconst : (16 : ℝ) ^ 17 * 512 ≤ s ^ (2 / 10 : ℝ) := hs_2_10
    have h2 : (16 : ℝ) ^ 17 * (K * s ^ (7 / 10 : ℝ)) ≤ (1 / 4 : ℝ) * (K * (s ^ (9 / 10 : ℝ) / 128)) := by
      rw [hsplit]
      have hpos_ks : 0 ≤ K * s ^ (7 / 10 : ℝ) := by positivity
      have h3 : (1 / 4 : ℝ) * (K * (s ^ (7 / 10 : ℝ) * s ^ (2 / 10 : ℝ) / 128)) =
          (s ^ (2 / 10 : ℝ) / 512) * (K * s ^ (7 / 10 : ℝ)) := by ring
      rw [h3]
      exact mul_le_mul_of_nonneg_right (by linarith) hpos_ks
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLg_lb hK_pos.le) (by norm_num)))
  -- 2. few: f ≤ m_t
  have hfew : f ≤ m_t := by
    have h1 : (f : ℝ) ≤ (m_t : ℝ) := by
      have hf_le : (f : ℝ) ≤ 128 * K + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have h2 : 128 * K + 1 ≤ K * s ^ (7 / 10 : ℝ) / 2 := by nlinarith
      linarith
    exact_mod_cast h1
  -- 3. size: 2 * (16^17 * m_t) ≤ U_card
  have hsize : 2 * (16 ^ (15 + 2) * m_t) ≤ U_card := by
    have h1 : ((2 * (16 ^ (15 + 2) * m_t) : ℕ) : ℝ) ≤ (U_card : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
      have hsplit : s = s ^ (7 / 10 : ℝ) * s ^ (3 / 10 : ℝ) := by
        rw [← Real.rpow_add hs_pos]; norm_num
      have hconst : 8 * (16 : ℝ) ^ 17 ≤ s ^ (3 / 10 : ℝ) := hs_3_10
      have hpos_ks : 0 ≤ K * s ^ (7 / 10 : ℝ) := by positivity
      have h2 : 2 * ((16 : ℝ) ^ (15 + 2) * (m_t : ℝ)) ≤ 2 * ((16 : ℝ) ^ 17 * (K * s ^ (7 / 10 : ℝ))) := by gcongr
      have h3 : 2 * ((16 : ℝ) ^ 17 * (K * s ^ (7 / 10 : ℝ))) ≤ s * K / 4 := by
        have hr : s * K / 4 = (s ^ (3 / 10 : ℝ) / 4) * (K * s ^ (7 / 10 : ℝ)) := by
          conv_lhs => rw [hsplit]
          ring
        rw [hr, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) hpos_ks
      exact h2.trans (h3.trans hU_ge)
    exact_mod_cast h1
  -- 4. Economy 15 (16 * (16 * m_t)) u_t w_t
  have h2_3s4_le : (2 : ℝ) ^ (3 * s / 4) ≤ (n : ℝ) ^ (3 / 32 : ℝ) := by
    rw [hn_eq_2t, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hw2_le : w_t ^ 2 ≤ (n : ℝ) ^ (19 / 32 : ℝ) := by
    dsimp only [w_t]
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_natCast ((2 : ℝ) ^ (3 * s / 8)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 : (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
    have h2 : 3 * s / 8 * ((2 : ℕ) : ℝ) = 3 * s / 4 := by push_cast; ring
    rw [h1, h2]
    have h3 : (n : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (3 * s / 4) ≤
        (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 32 : ℝ) :=
      mul_le_mul_of_nonneg_left h2_3s4_le (by positivity)
    rw [← Real.rpow_add hn_pos] at h3
    have h19 : (1 / 2 : ℝ) + 3 / 32 = 19 / 32 := by norm_num
    rwa [h19] at h3
  have heco : TerminalTree.Economy 15 (16 * (16 * m_t)) u_t w_t := by
    unfold TerminalTree.Economy
    have hu_le : ((2 ^ 15 * u_t : ℕ) : ℝ) ≤ (2 : ℝ) ^ 20 * t ^ 2 := by
      dsimp only [u_t]; push_cast
      have : (h_t : ℝ) ^ 2 ≤ (2 * t) ^ 2 := pow_le_pow_left₀ (by positivity) hh_le2t 2
      nlinarith
    have ht2_le : t ^ 2 ≤ 1024 * (n : ℝ) ^ (2 / 16 : ℝ) := by
      have h1 := pow_le_pow_left₀ ht_pos.le ht_le_n16 2
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 16 : ℝ)), ← Real.rpow_mul hn_pos.le] at h1
      have h32 : (32 : ℝ) ^ 2 = 1024 := by norm_num
      have h16 : (1 / 16 : ℝ) * ((2 : ℕ) : ℝ) = 2 / 16 := by norm_num
      rwa [h32, h16] at h1
    have hlhs : w_t ^ 2 * (2 * ((2 ^ 15 * u_t : ℕ) : ℝ)) ≤
        (2 : ℝ) ^ 31 * (n : ℝ) ^ (23 / 32 : ℝ) := by
      have h1 : w_t ^ 2 * (2 * ((2 ^ 15 * u_t : ℕ) : ℝ)) ≤
          (n : ℝ) ^ (19 / 32 : ℝ) * (2 * ((2 : ℝ) ^ 20 * (1024 * (n : ℝ) ^ (2 / 16 : ℝ)))) := by
        gcongr
        exact hu_le.trans (mul_le_mul_of_nonneg_left ht2_le (by positivity))
      refine h1.trans ?_
      have hmul : (n : ℝ) ^ (19 / 32 : ℝ) * (n : ℝ) ^ (2 / 16 : ℝ) = (n : ℝ) ^ (23 / 32 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hrew : (n : ℝ) ^ (19 / 32 : ℝ) * (2 * ((2 : ℝ) ^ 20 * (1024 * (n : ℝ) ^ (2 / 16 : ℝ)))) =
          (2 : ℝ) ^ 31 * ((n : ℝ) ^ (19 / 32 : ℝ) * (n : ℝ) ^ (2 / 16 : ℝ)) := by ring
      rw [hrew, hmul]
    have hrhs : (2 : ℝ) ^ 31 * (n : ℝ) ^ (23 / 32 : ℝ) ≤ ((16 * (16 * m_t) : ℕ) : ℝ) := by
      have h1 : (n : ℝ) ^ (15 / 16 : ℝ) / 32 ≤ (m_t : ℝ) := by
        have hks : K ≤ K * s ^ (7 / 10 : ℝ) / 2 := by nlinarith
        exact hK_ge_n1516.trans (hks.trans hm_ge)
      have h2 : (2 : ℝ) ^ 31 * (n : ℝ) ^ (23 / 32 : ℝ) ≤ (n : ℝ) ^ (15 / 16 : ℝ) := by
        have hmul : (n : ℝ) ^ (15 / 16 : ℝ) = (n : ℝ) ^ (23 / 32 : ℝ) * (n : ℝ) ^ (7 / 32 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        rw [hmul]
        have h7 : (2 : ℝ) ^ (31 : ℕ) ≤ (n : ℝ) ^ (7 / 32 : ℝ) :=
          (two_pow_le_two_pow 31 60 (by omega)).trans
            (hn_1_32_big.trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
        rw [mul_comm ((2 : ℝ) ^ (31 : ℕ))]
        exact mul_le_mul_of_nonneg_left h7 (Real.rpow_nonneg hn_pos.le (23 / 32 : ℝ))
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      linarith only [h1, h2]
    exact hlhs.trans hrhs
  -- 5. Ready (k + l) r h_t m_t u_t ρ b_t w_t c
  have hm_le_n : m_t ≤ k + l := by
    rw [hkl]
    have h1 : (m_t : ℝ) ≤ (n : ℝ) := by
      have hs7 : s ^ (7 / 10 : ℝ) ≤ s := by
        have h := Real.rpow_le_rpow_of_exponent_le (by linarith only [hs_ge1000] : (1 : ℝ) ≤ s) (by norm_num : (7 / 10 : ℝ) ≤ 1)
        rwa [Real.rpow_one] at h
      have hst : K * s ≤ (n : ℝ) := by
        dsimp only [K]
        rw [div_mul_eq_mul_div, div_le_iff₀ ht_pos]
        nlinarith
      exact hm_le.trans ((mul_le_mul_of_nonneg_left hs7 hK_pos.le).trans hst)
    exact_mod_cast h1
  have hρ_pos : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hρ_le1 : ρ ≤ 1 := by
    dsimp only [ρ]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hw_ge1 : 1 ≤ w_t := by
    dsimp only [w_t]
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * s / 8) := Real.one_le_rpow (by norm_num) (by linarith)
    nlinarith
  have hρ_eq : ρ = (n : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ (-3 * s) := by
    dsimp only [ρ]
    rw [show -2 * t - 3 * s = (-2 * t) + (-3 * s) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), hn_eq_2t,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 2; ring
  have hlow : ((r : ℝ) + 1) * ρ ≤ b_t := by
    have hr2 : (r : ℝ) + 1 ≤ 2 * (n : ℝ) ^ 2 := by
      have hrN : r + 1 ≤ 2 * n ^ 2 := by
        have h10 : 10 ≤ n := by exact_mod_cast hn_ge10
        unfold CutRanks.totalCost at hr_le
        nlinarith only [hr_le, h10]
      have hrR : ((r + 1 : ℕ) : ℝ) ≤ ((2 * n ^ 2 : ℕ) : ℝ) := by exact_mod_cast hrN
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hrR
    rw [hρ_eq]
    dsimp only [b_t]
    have hn2 : (n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ (-2 : ℝ) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hn_pos]; norm_num
    have hstep : ((r : ℝ) + 1) * ((n : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ (-3 * s)) ≤
        (2 * (n : ℝ) ^ (2 : ℕ)) * ((n : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ (-3 * s)) := by gcongr
    refine hstep.trans_eq ?_
    calc (2 * (n : ℝ) ^ (2 : ℕ)) * ((n : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ (-3 * s))
        = 2 * ((n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ (-2 : ℝ)) * (2 : ℝ) ^ (-3 * s) := by ring
      _ = 2 * (2 : ℝ) ^ (-3 * s) := by rw [hn2, mul_one]
  have hsingle : 1 ≤ b_t * w_t ^ 4 := by
    dsimp only [b_t, w_t]
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_natCast ((2 : ℝ) ^ (3 * s / 8)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 : (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 := by norm_num
    have h2 : 3 * s / 8 * ((4 : ℕ) : ℝ) = 3 * s / 2 := by push_cast; ring
    rw [h1, h2, Real.rpow_one]
    have hcomb : (2 : ℝ) ^ (-3 * s) * (2 : ℝ) ^ (3 * s / 2) = (2 : ℝ) ^ (-3 * s / 2) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    have hrew : 2 * (2 : ℝ) ^ (-3 * s) * ((n : ℝ) * (2 : ℝ) ^ (3 * s / 2)) =
        2 * ((n : ℝ) * ((2 : ℝ) ^ (-3 * s) * (2 : ℝ) ^ (3 * s / 2))) := by ring
    rw [hrew, hcomb, hn_eq_2t, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hge : (1 : ℝ) ≤ (2 : ℝ) ^ (t + -3 * s / 2) :=
      Real.one_le_rpow (by norm_num) (by linarith)
    linarith
  have hdouble : 1 ≤ ρ * w_t ^ 8 := by
    rw [hρ_eq]
    dsimp only [w_t]
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_natCast ((2 : ℝ) ^ (3 * s / 8)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 : (1 / 4 : ℝ) * ((8 : ℕ) : ℝ) = 2 := by norm_num
    have h2 : 3 * s / 8 * ((8 : ℕ) : ℝ) = 3 * s := by push_cast; ring
    rw [h1, h2]
    have hcomb1 : (n : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (2 : ℝ) = 1 := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hcomb2 : (2 : ℝ) ^ (-3 * s) * (2 : ℝ) ^ (3 * s) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
    have hrew : (n : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ (-3 * s) * ((n : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (3 * s)) =
        ((n : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (2 : ℝ)) * ((2 : ℝ) ^ (-3 * s) * (2 : ℝ) ^ (3 * s)) := by ring
    rw [hrew, hcomb1, hcomb2, mul_one]
  have hsmall_ready : 2 * (c * b_t) + 2 * TerminalTests.charge h_t (k + l) ρ c < 1 := by
    have hcb : 2 * (c * b_t) < 1 / 4 := by
      dsimp only [b_t]
      have h2s : 16 * c < (2 : ℝ) ^ (3 * s) := by
        have h1 : 3 * s ≤ (2 : ℝ) ^ (3 * s) := linear_le_two_rpow (3 * s) (by linarith)
        have h2 : c ≤ c ^ 2 := by nlinarith
        linarith
      have hneg : (2 : ℝ) ^ (-3 * s) = ((2 : ℝ) ^ (3 * s))⁻¹ := by
        rw [show (-3 * s : ℝ) = -(3 * s) by ring, Real.rpow_neg (by norm_num)]
      rw [hneg]
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (3 * s) := by positivity
      have : 2 * (c * (2 * ((2 : ℝ) ^ (3 * s))⁻¹)) = (4 * c) / (2 : ℝ) ^ (3 * s) := by ring
      rw [this, div_lt_iff₀ hpos2]
      linarith
    have hchg : 2 * TerminalTests.charge h_t (k + l) ρ c < 1 / 4 := by
      rw [hkl]
      unfold TerminalTests.charge
      have hρ_pow : ρ ^ (h_t ^ 2 - h_t) =
          (n : ℝ) ^ (-2 * ((h_t ^ 2 - h_t : ℕ) : ℝ)) * (2 : ℝ) ^ (-3 * s * ((h_t ^ 2 - h_t : ℕ) : ℝ)) := by
        rw [hρ_eq, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-2 : ℝ)), ← Real.rpow_mul hn_pos.le,
            ← Real.rpow_natCast ((2 : ℝ) ^ (-3 * s)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hn_pow : (n : ℝ) ^ (2 * h_t ^ 2) * (n : ℝ) ^ (-2 * ((h_t ^ 2 - h_t : ℕ) : ℝ)) =
          (n : ℝ) ^ (2 * (h_t : ℝ)) := by
        rw [← Real.rpow_natCast (n : ℝ), ← Real.rpow_add hn_pos]
        congr 1
        have hsubR : ((h_t ^ 2 - h_t : ℕ) : ℝ) = (h_t : ℝ) ^ 2 - (h_t : ℝ) := by
          rw [Nat.cast_sub (by nlinarith only [hh_ge3])]; push_cast; ring
        rw [hsubR]; push_cast; ring
      have hn_2h_le : (n : ℝ) ^ (2 * (h_t : ℝ)) ≤ (4 : ℝ) ^ (h_t ^ 2) := by
        rw [hn_eq_2t, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have ht_le_h : t ≤ (h_t : ℝ) := Nat.le_ceil t
        have h4 : (4 : ℝ) ^ (h_t ^ 2) = (2 : ℝ) ^ (2 * ((h_t ^ 2 : ℕ) : ℝ)) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul, ← Real.rpow_natCast]
          push_cast; rfl
        rw [h4]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; nlinarith only [ht_le_h, ht_pos])
      have h2_neg_le : (2 : ℝ) ^ (-3 * s * ((h_t ^ 2 - h_t : ℕ) : ℝ)) ≤
          ((2 : ℝ) ^ (-2 * s)) ^ (h_t ^ 2) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-2 * s)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hsubR : ((h_t ^ 2 - h_t : ℕ) : ℝ) = (h_t : ℝ) ^ 2 - (h_t : ℝ) := by
          rw [Nat.cast_sub (by nlinarith only [hh_ge3])]; push_cast; ring
        rw [hsubR]; push_cast
        have hh3R : (3 : ℝ) ≤ (h_t : ℝ) := by exact_mod_cast hh_ge3
        have hht : 3 * (h_t : ℝ) ≤ (h_t : ℝ) ^ 2 := by nlinarith only [hh3R]
        nlinarith only [hht, hs_pos]
      have hbase_le : 16 * c ^ 2 * (2 : ℝ) ^ (-2 * s) ≤ 1 / 4 := by
        have h2s : 64 * c ^ 2 ≤ (2 : ℝ) ^ (2 * s) := by
          have h1 : 2 * s ≤ (2 : ℝ) ^ (2 * s) := linear_le_two_rpow (2 * s) (by linarith)
          linarith
        have hneg : (2 : ℝ) ^ (-2 * s) = ((2 : ℝ) ^ (2 * s))⁻¹ := by
          rw [show (-2 * s : ℝ) = -(2 * s) by ring, Real.rpow_neg (by norm_num)]
        rw [hneg]
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (2 * s) := by positivity
        have : 16 * c ^ 2 * ((2 : ℝ) ^ (2 * s))⁻¹ = (16 * c ^ 2) / (2 : ℝ) ^ (2 * s) := by ring
        rw [this, div_le_iff₀ hpos2]
        linarith
      have hrew : (4 : ℝ) ^ (h_t ^ 2) * (n : ℝ) ^ (2 * h_t ^ 2) * ρ ^ (h_t ^ 2 - h_t) * c ^ (2 * h_t ^ 2) =
          (4 : ℝ) ^ (h_t ^ 2) * ((n : ℝ) ^ (2 * h_t ^ 2) * (n : ℝ) ^ (-2 * ((h_t ^ 2 - h_t : ℕ) : ℝ))) *
          (2 : ℝ) ^ (-3 * s * ((h_t ^ 2 - h_t : ℕ) : ℝ)) * (c ^ 2) ^ (h_t ^ 2) := by
        rw [hρ_pow, ← pow_mul]; ring
      rw [hrew, hn_pow]
      have hstep : (4 : ℝ) ^ (h_t ^ 2) * (n : ℝ) ^ (2 * (h_t : ℝ)) *
          (2 : ℝ) ^ (-3 * s * ((h_t ^ 2 - h_t : ℕ) : ℝ)) * (c ^ 2) ^ (h_t ^ 2) ≤
          (16 * c ^ 2 * (2 : ℝ) ^ (-2 * s)) ^ (h_t ^ 2) := by
        have h1 : (4 : ℝ) ^ (h_t ^ 2) * (n : ℝ) ^ (2 * (h_t : ℝ)) *
            (2 : ℝ) ^ (-3 * s * ((h_t ^ 2 - h_t : ℕ) : ℝ)) * (c ^ 2) ^ (h_t ^ 2) ≤
            (4 : ℝ) ^ (h_t ^ 2) * (4 : ℝ) ^ (h_t ^ 2) *
            ((2 : ℝ) ^ (-2 * s)) ^ (h_t ^ 2) * (c ^ 2) ^ (h_t ^ 2) := by gcongr
        refine h1.trans_eq ?_
        rw [← mul_pow, ← mul_pow, ← mul_pow]
        congr 1; ring
      have hpow_le : (16 * c ^ 2 * (2 : ℝ) ^ (-2 * s)) ^ (h_t ^ 2) ≤ (1 / 4 : ℝ) ^ (h_t ^ 2) :=
        pow_le_pow_left₀ (by positivity) hbase_le _
      have h4_le : (1 / 4 : ℝ) ^ (h_t ^ 2) ≤ (1 / 4 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith only [hh_ge3])
      linarith [show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num]
    linarith
  have hready : TerminalTests.Ready (k + l) r h_t m_t u_t ρ b_t w_t c :=
    ⟨hh_ge3, hm_le_n, hm_pos, le_rfl, hρ_pos, hρ_le1, hw_ge1, by linarith, hlow, hsingle, hdouble, hsmall_ready⟩
  -- 6. enough: 2 * a_t ≤ m_t
  have henough : 2 * a_t ≤ m_t := Nat.mul_div_le m_t 2
  -- 7. room: 2048 * h_t^4 * (3 * h_t^2) ≤ a_t
  have hroom : 2048 * h_t ^ 4 * (3 * h_t ^ 2) ≤ a_t := by
    have h1 : ((2048 * h_t ^ 4 * (3 * h_t ^ 2) : ℕ) : ℝ) ≤ (a_t : ℝ) := by
      push_cast
      have hlhs : 2048 * (h_t : ℝ) ^ 4 * (3 * (h_t : ℝ) ^ 2) = 6144 * (h_t : ℝ) ^ 6 := by ring
      rw [hlhs]
      have hht6 : (h_t : ℝ) ^ 6 ≤ (64 * (n : ℝ) ^ (1 / 16 : ℝ)) ^ 6 :=
        pow_le_pow_left₀ (by positivity) (hh_le2t.trans (by linarith)) 6
      have hpow6 : (64 * (n : ℝ) ^ (1 / 16 : ℝ)) ^ 6 = 64 ^ 6 * (n : ℝ) ^ (6 / 16 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 16 : ℝ)), ← Real.rpow_mul hn_pos.le]
        norm_num
      rw [hpow6] at hht6
      have hrhs : 6144 * (64 ^ 6 * (n : ℝ) ^ (6 / 16 : ℝ)) ≤ (n : ℝ) ^ (15 / 16 : ℝ) / 32 := by
        have hmul : (n : ℝ) ^ (15 / 16 : ℝ) = (n : ℝ) ^ (6 / 16 : ℝ) * (n : ℝ) ^ (9 / 16 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        rw [hmul]
        have h9 : 32 * 6144 * 64 ^ 6 ≤ (n : ℝ) ^ (9 / 16 : ℝ) :=
          le_trans (by norm_num) (hn_1_16.trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
        nlinarith [Real.rpow_pos_of_pos hn_pos (6 / 16 : ℝ)]
      have hK_le_a : K ≤ (a_t : ℝ) := (by nlinarith : K ≤ K * s ^ (7 / 10 : ℝ) / 5).trans ha_ge
      exact (mul_le_mul_of_nonneg_left hht6 (by norm_num)).trans (hrhs.trans (hK_ge_n1516.trans hK_le_a))
    exact_mod_cast h1
  -- 8 & 9. reserve and excess
  have ⟨hreserve, hexcess⟩ := term_reserve_excess n k l e_tail a_t t K s
    ht_ge hs_pos hK_pos rfl hs_le hkl hk_eq he_le ha_ge ha_le hs_3_10 hs_4_10 hs_7_10_ge1000 hK_ge100
  exact ⟨h_t, m_t, u_t, a_t, b_t, w_t,
    hsmall, hfew, hsize, heco, hready, henough, hroom, hreserve, hexcess⟩

/-- Asymptotic instantiation of ALL numeric parameters for `rolling_terminal_obstruction`
with `d = 15` (`2^(15+1) = 2^16 = H`). Works uniformly for all `n ≥ N₀` and `s ≥ S₀`
with `s ≤ logTwo n / 8`. -/
theorem asymp_terminal_params :
    ∃ (N₀ S₀ : ℝ), (2 : ℝ) ^ 256 ≤ N₀ ∧ (2 : ℝ) ^ 120 ≤ S₀ ∧
      ∀ (n r k l e_tail U_card : ℕ) (s L_g : ℝ),
        N₀ ≤ (n : ℝ) → S₀ ≤ s → s ≤ logTwo n / 8 →
        r ≤ CutRanks.totalCost n →
        k + l = n →
        k = n - ⌊s * ((n : ℝ) / logTwo n) / 2⌋₊ →
        (e_tail : ℝ) ≤ 16 * s * ((n : ℝ) / logTwo n) ^ 2 →
        s * ((n : ℝ) / logTwo n) / 4 ≤ (U_card : ℝ) →
        s / 128 ≤ L_g →
        let t := logTwo n
        let K := (n : ℝ) / t
        let ρ := (2 : ℝ) ^ (-2 * t - 3 * s)
        let p := 1 / (K * L_g ^ (9 / 10 : ℝ))
        let f := ⌈128 * K⌉₊
        ∃ (h_t m_t u_t a_t : ℕ) (b_t w_t : ℝ),
          ((16 ^ (15 + 2) * m_t : ℕ) : ℝ) * p ≤ 1 / 4 ∧
          f ≤ m_t ∧
          2 * (16 ^ (15 + 2) * m_t) ≤ U_card ∧
          TerminalTree.Economy 15 (16 * (16 * m_t)) u_t w_t ∧
          TerminalTests.Ready (k + l) r h_t m_t u_t ρ b_t w_t (TerminalTree.comparison 15) ∧
          2 * a_t ≤ m_t ∧
          2048 * h_t ^ 4 * (3 * h_t ^ 2) ≤ a_t ∧
          (k + 2) * a_t + e_tail ≤ (k + 2) * (2 * l + 1) ∧
          17 * e_tail < a_t ^ 2 :=
  asymp_terminal_params_aux (TerminalTree.comparison 15) (TerminalTree.comparison_pos 15)

end
end MultiplicationBudget.RollingFourier
