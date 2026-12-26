module
public import RollingFourier.GlobalRollingCost
public import RollingFourier.ScaleResidual
public import RollingFourier.PreparationEndpoint
public import RollingFourier.SamplingCharge

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset MeasureTheory OriginalOuter OriginalIndex WeightedSinc DiscreteFourier ActivationBudget ActivationPartition
noncomputable section

/-- Geometric sum of u_i / L_i for decreasing scales L_1 >= (3/2) L_2 >= ... >= L_g
with 2 <= Real.log (L_g), controlled by the smallest scale L_g. -/
theorem reverse_logarithmic_residual_sum (L : ℕ → ℝ) (g : ℕ) (hg : 0 < g)
    (hL : ∀ i ∈ Icc 1 g, 0 < L i)
    (hlog : ∀ i ∈ Icc 1 g, 2 ≤ Real.log (L i))
    (hstep : ∀ i, 1 ≤ i → i < g → (3 / 2 : ℝ) * L (i + 1) ≤ L i) :
    (∑ i ∈ Icc 1 g, (Real.log (L i) / Real.log 2) / L i) ≤
      ((Real.log (L g) / Real.log 2) / L g) / (1 - Real.sqrt (2 / 3)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let Lrev : ℕ → ℝ := fun k => if k < g then L (g - k) else (3 / 2 : ℝ) ^ (k - g + 1) * L 1
  have hLrev_pos : ∀ k, 0 < Lrev k := by
    intro k; dsimp [Lrev]; split_ifs with hk
    · exact hL (g - k) (mem_Icc.2 ⟨by omega, by omega⟩)
    · have h1 := hL 1 (mem_Icc.2 ⟨le_rfl, hg⟩); positivity
  have hLrev_step : ∀ k, (3 / 2 : ℝ) * Lrev k ≤ Lrev (k + 1) := by
    intro k; dsimp [Lrev]; split_ifs with h1 h2
    · have hidx1 : 1 ≤ g - (k + 1) := by omega
      have hidx2 : g - (k + 1) < g := by omega
      have hst := hstep (g - (k + 1)) hidx1 hidx2
      rwa [show g - (k + 1) + 1 = g - k by omega] at hst
    · have hkg : k + 1 = g := by omega
      have hsub : g - k = 1 := by omega
      rw [hsub, show k + 1 - g + 1 = 1 by omega, pow_one]
    · omega
    · rw [show k + 1 - g + 1 = (k - g + 1) + 1 by omega, pow_succ]
      ring_nf; exact le_rfl
  have hLrev_log : ∀ k, 2 ≤ Real.log (Lrev k) := by
    intro k
    induction k with
    | zero =>
      simp only [Lrev, hg, ↓reduceIte, Nat.sub_zero]
      exact hlog g (mem_Icc.2 ⟨hg, le_rfl⟩)
    | succ k ih =>
      have hle : Lrev k ≤ Lrev (k + 1) := by
        have hpos := hLrev_pos k
        linarith [hLrev_step k]
      exact ih.trans (Real.log_le_log (hLrev_pos k) hle)
  have hsum_eq : (∑ i ∈ Icc 1 g, Real.log (L i) / L i) =
      ∑ k ∈ range g, Real.log (Lrev k) / Lrev k := by
    refine sum_bij (fun i _ => g - i) ?_ ?_ ?_ ?_
    · intro i hi; obtain ⟨h1, h2⟩ := mem_Icc.1 hi; exact mem_range.2 (by omega)
    · intro i₁ hi₁ i₂ hi₂ heq; obtain ⟨_, h21⟩ := mem_Icc.1 hi₁; obtain ⟨_, h22⟩ := mem_Icc.1 hi₂; omega
    · intro k hk; have hkg := mem_range.1 hk
      exact ⟨g - k, mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      obtain ⟨h1, h2⟩ := mem_Icc.1 hi
      have hlt : g - i < g := by omega
      simp only [Lrev, hlt, ↓reduceIte, show g - (g - i) = i by omega]
  have hmain := logarithmic_residual_sum Lrev g hLrev_pos hLrev_log hLrev_step
  have h0 : Lrev 0 = L g := by simp [Lrev, hg]
  rw [h0] at hmain
  rw [← hsum_eq] at hmain
  have hdiv := div_le_div_of_nonneg_right hmain hlog2.le
  calc
    (∑ i ∈ Icc 1 g, (Real.log (L i) / Real.log 2) / L i)
      = (∑ i ∈ Icc 1 g, Real.log (L i) / L i) / Real.log 2 := by
        rw [sum_div]
        apply sum_congr rfl
        intro i _; ring
    _ ≤ (Real.log (L g) / L g / (1 - Real.sqrt (2 / 3))) / Real.log 2 := hdiv
    _ = ((Real.log (L g) / Real.log 2) / L g) / (1 - Real.sqrt (2 / 3)) := by ring

/-- Geometric sum of L_i * log₂(L_i) for decreasing scales L_1 >= (3/2) L_2 >= ... >= L_g >= 2,
controlled by the largest scale L_1 <= t. -/
theorem forward_scale_log_sum (L : ℕ → ℝ) (g : ℕ) (hg : 0 < g)
    (hL : ∀ i ∈ Icc 1 g, 2 ≤ L i)
    (hstep : ∀ i, 1 ≤ i → i < g → (3 / 2 : ℝ) * L (i + 1) ≤ L i) :
    (∑ i ∈ Icc 1 g, L i * (Real.log (L i) / Real.log 2)) ≤
      3 * L 1 * (Real.log (L 1) / Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let a : ℕ → ℝ := fun k => if k < g then L (k + 1) * (Real.log (L (k + 1)) / Real.log 2) else 0
  have ha0 : 0 ≤ a 0 := by
    simp only [a, hg, ↓reduceIte, zero_add]
    have h1 := hL 1 (mem_Icc.2 ⟨le_rfl, hg⟩)
    have : 0 ≤ Real.log (L 1) := Real.log_nonneg (by linarith)
    positivity
  have hstep_a : ∀ k, a (k + 1) ≤ (2 / 3 : ℝ) * a k := by
    intro k; dsimp [a]
    by_cases h1 : k + 1 < g <;> by_cases h2 : k < g <;> simp only [h1, h2, ↓reduceIte]
    · have hst := hstep (k + 1) (by omega) (by omega)
      have hL1 : 0 < L (k + 2) := by linarith [hL (k + 2) (mem_Icc.2 ⟨by omega, by omega⟩)]
      have hL2 : L (k + 2) ≤ L (k + 1) := by linarith
      have hlog_le : Real.log (L (k + 2)) / Real.log 2 ≤ Real.log (L (k + 1)) / Real.log 2 :=
        div_le_div_of_nonneg_right (Real.log_le_log hL1 hL2) hlog2.le
      have hlog_nonneg : 0 ≤ Real.log (L (k + 2)) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by linarith [hL (k + 2) (mem_Icc.2 ⟨by omega, by omega⟩)])) hlog2.le
      have hL_le : L (k + 2) ≤ (2 / 3 : ℝ) * L (k + 1) := by linarith
      calc
        L (k + 2) * (Real.log (L (k + 2)) / Real.log 2)
          ≤ ((2 / 3 : ℝ) * L (k + 1)) * (Real.log (L (k + 1)) / Real.log 2) :=
            mul_le_mul hL_le hlog_le hlog_nonneg (by linarith)
        _ = (2 / 3 : ℝ) * (L (k + 1) * (Real.log (L (k + 1)) / Real.log 2)) := by ring
    · omega
    · have h2' := hL (k + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
      have : 0 ≤ Real.log (L (k + 1)) := Real.log_nonneg (by linarith)
      positivity
    · linarith
  have hsum_eq : (∑ i ∈ Icc 1 g, L i * (Real.log (L i) / Real.log 2)) = ∑ k ∈ range g, a k := by
    refine sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
    · intro i hi; obtain ⟨h1, h2⟩ := mem_Icc.1 hi; exact mem_range.2 (by omega)
    · intro i₁ hi₁ i₂ hi₂ heq; obtain ⟨h11, _⟩ := mem_Icc.1 hi₁; obtain ⟨h12, _⟩ := mem_Icc.1 hi₂; omega
    · intro k hk; have hlt := mem_range.1 hk
      exact ⟨k + 1, mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      obtain ⟨h1, h2⟩ := mem_Icc.1 hi
      have hlt : i - 1 < g := by omega
      simp only [a, hlt, ↓reduceIte, show i - 1 + 1 = i by omega]
  rw [hsum_eq]
  have hgc := geometric_charge a g (2 / 3 : ℝ) ha0 (by norm_num) (by norm_num) hstep_a
  have ha0_eq : a 0 = L 1 * (Real.log (L 1) / Real.log 2) := by simp [a, hg]
  rw [ha0_eq] at hgc
  have h13 : (1 : ℝ) - 2 / 3 = 1 / 3 := by norm_num
  rw [h13] at hgc
  linarith

/-- Explicit global Fourier H-fold convolution bound (ROLLING-POOLS Lemma (1) Part 1, H = 2^16)
wiring PreparationEndpoint + RollingTree.linearPrice_rows + uniform_rejection_total +
PreparationTrace.relative_price_bound + tree_normalized_total. -/
theorem rolling_fourier_H_convolution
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
    -- Tree row parameters and global cost rate eta
    (R η : ℝ) (_hR : 0 ≤ R) (_hη : 0 ≤ η)
    (hcount : ((trace.tree.rows (2 ^ 15)).length : ℝ) ≤ n ^ 4 / 2)
    (herror : ∀ r ∈ trace.tree.rows (2 ^ 15), r.err ≤ 2 * n ^ (-12 : ℝ))
    (hrej_sum : (∑ i : Fin (trace.tree.rows (2 ^ 15)).length,
      (((trace.tree.rows (2 ^ 15))[i.val]).exponent : ℝ) *
        ((trace.tree.rows (2 ^ 15))[i.val]).eps) +
      (∑ i : Fin (trace.tree.rows (2 ^ 15)).length,
        (((trace.tree.rows (2 ^ 15))[i.val]).exponent : ℝ) *
          ((trace.tree.rows (2 ^ 15))[i.val]).rel) ≤ η * (R + 1) * Real.log 2) :
    ∀ a : ℤ,
      OriginalOuter.atom (sampleWeight p.w (2 ^ 16)) (samples p.x (2 ^ 16)) a ≤
        (2 : ℝ) ^ (η * (R + 1)) *
          ((2 : ℝ) ^ 62 * (logTwo n / (sourceUnionOne g G).card) *
            (2 : ℝ) ^ (-target (sourceUnionOne g G) (logTwo n)) + n ^ (-8 : ℝ)) := by
  intro a
  have h2h : 2 * (2 ^ 15 : ℕ) = 2 ^ 16 := by norm_num
  have hh' : ∀ i ∈ indices g, (2 : ℝ) ^ 71 * L i * logTwo (L i) ≤
      ((2 * 2 ^ 15 * 2 ^ (d i) : ℕ) : ℝ) := by
    intro i hi
    simpa [h2h] using hh i hi
  have hmain := preparation_fourier_endpoint trace (2 ^ 15) a L n hd hn hP hpos hbase hscale hsize hh' hG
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

/-- Explicit uniform vanishing of the exponent rate eta(u_g, L_g, t, n) =
C_exp * (1/u_g^3 + u_g/L_g + t * log₂(t) * n^(-1/10)) as L_g -> infinity
(with n large enough that t * log₂(t) * n^(-1/10) <= 1 / u_g^3). -/
theorem rolling_eta_vanishes (C_exp ε : ℝ) (hC : 0 < C_exp) (hε : 0 < ε) :
    ∃ L₀ : ℝ, 16 ≤ L₀ ∧ ∀ L_g t n : ℝ, L₀ ≤ L_g →
      0 < t → 0 < n →
      t * (Real.log t / Real.log 2) * n ^ (-1 / 10 : ℝ) ≤ 1 / (Real.log L_g / Real.log 2) ^ 3 →
      let u_g := Real.log L_g / Real.log 2
      C_exp * (1 / u_g ^ 3 + u_g / L_g + t * (Real.log t / Real.log 2) * n ^ (-1 / 10 : ℝ)) ≤ ε := by
  let M : ℝ := max 3840 ((3 * C_exp / ε) + 1)
  have hM3840 : 3840 ≤ M := le_max_left _ _
  have hM4 : 4 ≤ M := by linarith
  have hMpos : 0 < M := by linarith
  refine ⟨(2 : ℝ) ^ M, ?_, ?_⟩
  · calc
      (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ M := Real.rpow_le_rpow_of_exponent_le (by norm_num) hM4
  · intro L_g t n hLg ht hn htail
    dsimp only
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hLg_pos : 0 < L_g := (by positivity : (0 : ℝ) < (2 : ℝ) ^ M).trans_le hLg
    have hu_ge : M ≤ Real.log L_g / Real.log 2 := by
      have hln := Real.log_le_log (by positivity) hLg
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hln
      exact (le_div_iff₀ hlog2).2 (by linarith)
    have hu_pos : 0 < Real.log L_g / Real.log 2 := hMpos.trans_le hu_ge
    have hu_ge1 : 1 ≤ Real.log L_g / Real.log 2 := by linarith
    have hinv3 : 1 / (Real.log L_g / Real.log 2) ^ 3 ≤ ε / (3 * C_exp) := by
      have hcu : M ≤ (Real.log L_g / Real.log 2) ^ 3 := by
        calc
          M ≤ Real.log L_g / Real.log 2 := hu_ge
          _ = (Real.log L_g / Real.log 2) * 1 := (mul_one _).symm
          _ ≤ (Real.log L_g / Real.log 2) * (Real.log L_g / Real.log 2) ^ 2 :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hu_ge1) hu_pos.le
          _ = (Real.log L_g / Real.log 2) ^ 3 := by ring
      have hM_gt : 3 * C_exp / ε ≤ M := by
        have := le_max_right (3840 : ℝ) ((3 * C_exp / ε) + 1)
        linarith
      have hden : 3 * C_exp / ε ≤ (Real.log L_g / Real.log 2) ^ 3 := hM_gt.trans hcu
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := (div_le_iff₀ hε).1 hden
      linarith
    have hu_over_L : (Real.log L_g / Real.log 2) / L_g ≤ 1 / (Real.log L_g / Real.log 2) ^ 3 := by
      have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      have hLg1 : 1 ≤ L_g := (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hMpos.le).trans hLg
      have hexp5 : (Real.log L_g) ^ 5 / (Nat.factorial 5 : ℝ) ≤ L_g := by
        simpa [Real.exp_log hLg_pos] using Real.pow_div_factorial_le_exp (Real.log L_g) (Real.log_nonneg hLg1) 5
      have hln_ge : (Real.log L_g / Real.log 2) / 2 ≤ Real.log L_g := by
        have h1 : Real.log L_g / Real.log 2 * (1 / 2 : ℝ) ≤ Real.log L_g / Real.log 2 * Real.log 2 :=
          mul_le_mul_of_nonneg_left hlog2_half.le hu_pos.le
        rw [div_mul_cancel₀ _ hlog2.ne'] at h1
        linarith
      have hu4_le : (Real.log L_g / Real.log 2) ^ 4 ≤ L_g := by
        have hpow5 : ((Real.log L_g / Real.log 2) / 2) ^ 5 ≤ (Real.log L_g) ^ 5 :=
          pow_le_pow_left₀ (by positivity) hln_ge 5
        have h3840 : (3840 : ℝ) ≤ Real.log L_g / Real.log 2 := hM3840.trans hu_ge
        have hfac : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
        rw [hfac] at hexp5
        have hstep1 : (Real.log L_g / Real.log 2) ^ 5 / 3840 ≤ L_g := by
          have : (Real.log L_g / Real.log 2) ^ 5 / 3840 =
              ((Real.log L_g / Real.log 2) / 2) ^ 5 / 120 := by ring
          rw [this]
          exact (div_le_div_of_nonneg_right hpow5 (by norm_num)).trans hexp5
        have hstep2 : (Real.log L_g / Real.log 2) ^ 4 ≤ (Real.log L_g / Real.log 2) ^ 5 / 3840 := by
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3840)]
          calc
            (Real.log L_g / Real.log 2) ^ 4 * 3840
              ≤ (Real.log L_g / Real.log 2) ^ 4 * (Real.log L_g / Real.log 2) :=
                mul_le_mul_of_nonneg_left h3840 (by positivity)
            _ = (Real.log L_g / Real.log 2) ^ 5 := by ring
        exact hstep2.trans hstep1
      rw [div_le_div_iff₀ hLg_pos (by positivity)]
      calc
        (Real.log L_g / Real.log 2) * (Real.log L_g / Real.log 2) ^ 3
          = (Real.log L_g / Real.log 2) ^ 4 := by ring
        _ ≤ L_g := hu4_le
        _ = 1 * L_g := (one_mul _).symm
    have h1 : 1 / (Real.log L_g / Real.log 2) ^ 3 + (Real.log L_g / Real.log 2) / L_g +
        t * (Real.log t / Real.log 2) * n ^ (-1 / 10 : ℝ) ≤ 3 * (ε / (3 * C_exp)) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left h1 hC.le
    calc
      _ ≤ C_exp * (3 * (ε / (3 * C_exp))) := hmul
      _ = ε := by field_simp [hC.ne']

end
end MultiplicationBudget.RollingFourier
