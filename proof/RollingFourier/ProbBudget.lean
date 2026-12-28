module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset
noncomputable section

/-- Elementary binomial upper bound `(n.choose k : ℝ) ≤ (e * n / k)^k` for `1 ≤ k`. -/
lemma choose_le_exp_pow (n k : ℕ) (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := by
    have hnat : n.choose k * k.factorial ≤ n ^ k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n k
    have hmul : (n.choose k : ℝ) * (k.factorial : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast hnat
    exact (le_div_iff₀ hfac_pos).2 hmul
  have h2 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  have h3 : (k : ℝ) ^ k ≤ Real.exp (k : ℝ) * (k.factorial : ℝ) := (div_le_iff₀ hfac_pos).1 h2
  have hexp : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_natCast_mul]; ring_nf
  rw [hexp] at h3
  have h4 : 1 / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k / (k : ℝ) ^ k := by
    rw [div_le_div_iff₀ hfac_pos (pow_pos hk_pos k)]
    simpa [one_mul, mul_comm] using h3
  calc
    (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := h1
    _ = (n : ℝ) ^ k * (1 / (k.factorial : ℝ)) := by ring
    _ ≤ (n : ℝ) ^ k * ((Real.exp 1) ^ k / (k : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
        rw [div_pow, mul_pow]; ring

/-- `Real.exp (-3) ≤ 1 / 10`. -/
lemma exp_neg_three_le_tenth : Real.exp (-3 : ℝ) ≤ 1 / 10 := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h3 : (10 : ℝ) ≤ Real.exp 3 := by
    have hpow : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [hpow]
    have : (2.5 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 3
    linarith [show (10 : ℝ) ≤ (2.5 : ℝ) ^ 3 by norm_num]
  rw [Real.exp_neg]
  exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact h3)

/-- `Real.exp 1 ^ 17 / 16 ^ 15 ≤ 1 / 20`. -/
lemma exp_17_div_16_15_le : (Real.exp 1) ^ 17 / (16 : ℝ) ^ 15 ≤ 1 / 20 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpow : (Real.exp 1) ^ 17 ≤ (3 : ℝ) ^ 17 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) 17
  have hnum : (3 : ℝ) ^ 17 / (16 : ℝ) ^ 15 ≤ 1 / 20 := by norm_num
  exact (div_le_div_of_nonneg_right hpow (by positivity)).trans hnum

/-- Term 3: Occupancy union bound over `c ∈ Icc b₀ bmax` is `≤ 1 / 10`. -/
lemma occupancy_sum_le_tenth (N b₀ bmax : ℕ) (cap : ℝ)
    (hb0 : 1 ≤ b₀) (hcap0 : 0 ≤ cap)
    (hNcap : (N : ℝ) / (b₀ : ℝ) * ((N : ℝ) * cap) ^ 15 ≤ 1) :
    (∑ c ∈ Icc b₀ bmax, (N.choose (16 * c) : ℝ) * ((16 * c).choose c : ℝ) * ((c : ℝ) * cap) ^ (15 * c)) ≤
      1 / 10 := by
  have hterm : ∀ c ∈ Icc b₀ bmax,
      (N.choose (16 * c) : ℝ) * ((16 * c).choose c : ℝ) * ((c : ℝ) * cap) ^ (15 * c) ≤
        (1 / 20 : ℝ) ^ c := by
    intro c hc
    have hcb : b₀ ≤ c := (mem_Icc.1 hc).1
    have hc1 : 1 ≤ c := hb0.trans hcb
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
    have hb0_pos : (0 : ℝ) < (b₀ : ℝ) := by exact_mod_cast hb0
    have hch1 := choose_le_exp_pow N (16 * c) (by omega)
    have hch2 := choose_le_exp_pow (16 * c) c hc1
    have hmul := mul_le_mul hch1 hch2 (by positivity) (by positivity)
    have hmul2 := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ ((c : ℝ) * cap) ^ (15 * c))
    have hrew :
        (Real.exp 1 * (N : ℝ) / ((16 * c : ℕ) : ℝ)) ^ (16 * c) *
        (Real.exp 1 * ((16 * c : ℕ) : ℝ) / (c : ℝ)) ^ c *
        ((c : ℝ) * cap) ^ (15 * c) =
        ((Real.exp 1) ^ 17 / (16 : ℝ) ^ 15 * ((N : ℝ) / (c : ℝ) * ((N : ℝ) * cap) ^ 15)) ^ c := by
      push_cast
      have h1 : (Real.exp 1 * (N : ℝ) / (16 * (c : ℝ))) ^ (16 * c) =
          ((Real.exp 1 * (N : ℝ) / (16 * (c : ℝ))) ^ 16) ^ c := by rw [← pow_mul]
      have h2 : ((c : ℝ) * cap) ^ (15 * c) = (((c : ℝ) * cap) ^ 15) ^ c := by rw [← pow_mul]
      rw [h1, h2, ← mul_pow, ← mul_pow]
      congr 1
      field_simp [hc_pos.ne']
    rw [hrew] at hmul2
    refine hmul2.trans (pow_le_pow_left₀ (by positivity) ?_ c)
    have hdiv : (N : ℝ) / (c : ℝ) ≤ (N : ℝ) / (b₀ : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg N) hb0_pos (Nat.cast_le.2 hcb)
    have hinner : (N : ℝ) / (c : ℝ) * ((N : ℝ) * cap) ^ 15 ≤ 1 :=
      (mul_le_mul_of_nonneg_right hdiv (by positivity)).trans hNcap
    calc
      (Real.exp 1) ^ 17 / (16 : ℝ) ^ 15 * ((N : ℝ) / (c : ℝ) * ((N : ℝ) * cap) ^ 15)
        ≤ (Real.exp 1) ^ 17 / (16 : ℝ) ^ 15 * 1 :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ ≤ 1 / 20 := by simpa using exp_17_div_16_15_le
  calc
    (∑ c ∈ Icc b₀ bmax, (N.choose (16 * c) : ℝ) * ((16 * c).choose c : ℝ) * ((c : ℝ) * cap) ^ (15 * c))
      ≤ ∑ c ∈ Icc b₀ bmax, (1 / 20 : ℝ) ^ c := sum_le_sum hterm
    _ ≤ ∑ c ∈ Icc 1 (max bmax 1), (1 / 20 : ℝ) ^ c := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro c hc; exact mem_Icc.2 ⟨hb0.trans (mem_Icc.1 hc).1, (mem_Icc.1 hc).2.trans (le_max_left _ _)⟩
        · intro c _ _; positivity
    _ ≤ 1 / 10 := by
        have hgeom : ∀ m : ℕ, ∑ c ∈ Icc 1 m, (1 / 20 : ℝ) ^ c ≤ (1 / 19 : ℝ) := by
          intro m
          have hsub : (∑ c ∈ Icc 1 m, (1 / 20 : ℝ) ^ c) =
              ((1 / 20 : ℝ) - (1 / 20 : ℝ) ^ (m + 1)) / (1 - (1 / 20 : ℝ)) := by
            induction m with
            | zero => simp
            | succ k ih =>
              have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
                ext x; simp only [mem_Icc, mem_insert]; omega
              rw [hIcc, sum_insert (by simp), ih]
              ring
          rw [hsub]
          have hnn : (0 : ℝ) ≤ (1 / 20 : ℝ) ^ (m + 1) := by positivity
          have hrew : ((1 / 20 : ℝ) - (1 / 20 : ℝ) ^ (m + 1)) / (1 - (1 / 20 : ℝ)) = 1 / 19 - (20 / 19 : ℝ) * (1 / 20 : ℝ) ^ (m + 1) := by ring
          rw [hrew]; linarith
        exact (hgeom (max bmax 1)).trans (by norm_num)

/-- Term 4: Multiplicity union bound `(N.choose (b_mult + 1)) * cap^b_mult ≤ 1 / 10`. -/
lemma multiplicity_le_tenth (N b_mult : ℕ) (cap : ℝ)
    (hcap0 : 0 ≤ cap) (hNcap : (N : ℝ) * cap ≤ 1 / 20)
    (hb_ge : 10 ≤ b_mult)
    (hb_log : Real.log (10 * (N : ℝ) + 1) / Real.log 2 ≤ (b_mult : ℝ)) :
    (N.choose (b_mult + 1) : ℝ) * cap ^ b_mult ≤ 1 / 10 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hch := choose_le_exp_pow N (b_mult + 1) (by omega)
  have h1 : (N.choose (b_mult + 1) : ℝ) * cap ^ b_mult ≤
      (Real.exp 1 * (N : ℝ) / ((b_mult + 1 : ℕ) : ℝ)) *
      (Real.exp 1 * (N : ℝ) * cap / ((b_mult + 1 : ℕ) : ℝ)) ^ b_mult := by
    have hmul := mul_le_mul_of_nonneg_right hch (by positivity : 0 ≤ cap ^ b_mult)
    have hrew : (Real.exp 1 * (N : ℝ) / ((b_mult + 1 : ℕ) : ℝ)) ^ (b_mult + 1) * cap ^ b_mult =
        (Real.exp 1 * (N : ℝ) / ((b_mult + 1 : ℕ) : ℝ)) *
        (Real.exp 1 * (N : ℝ) * cap / ((b_mult + 1 : ℕ) : ℝ)) ^ b_mult := by
      rw [pow_succ', mul_assoc, ← mul_pow]
      congr 2; ring
    rwa [hrew] at hmul
  have hb1 : (11 : ℝ) ≤ ((b_mult + 1 : ℕ) : ℝ) := by exact_mod_cast (show 11 ≤ b_mult + 1 by omega)
  have hfac1 : Real.exp 1 * (N : ℝ) / ((b_mult + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hfac2 : Real.exp 1 * (N : ℝ) * cap / ((b_mult + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    have : Real.exp 1 * ((N : ℝ) * cap) ≤ 3 * (1 / 20) :=
      mul_le_mul (by linarith) hNcap (by positivity) (by norm_num)
    linarith
  have hpow : (1 / 2 : ℝ) ^ b_mult ≤ 1 / (10 * (N : ℝ) + 1) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h10N : 0 < 10 * (N : ℝ) + 1 := by positivity
    have hmul_log : Real.log (10 * (N : ℝ) + 1) ≤ (b_mult : ℝ) * Real.log 2 := by
      rwa [div_le_iff₀ hlog2] at hb_log
    have hexp := Real.exp_le_exp.2 hmul_log
    rw [Real.exp_log h10N] at hexp
    have h2pow : Real.exp ((b_mult : ℝ) * Real.log 2) = (2 : ℝ) ^ b_mult := by
      rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    rw [h2pow] at hexp
    have hinv : (1 / 2 : ℝ) ^ b_mult = ((2 : ℝ) ^ b_mult)⁻¹ := by
      rw [one_div, inv_pow]
    rw [hinv, one_div]
    exact inv_anti₀ h10N hexp
  calc
    (N.choose (b_mult + 1) : ℝ) * cap ^ b_mult
      ≤ (N : ℝ) * (1 / 2 : ℝ) ^ b_mult :=
        h1.trans (mul_le_mul hfac1 (pow_le_pow_left₀ (by positivity) hfac2 b_mult) (by positivity) (Nat.cast_nonneg N))
    _ ≤ (N : ℝ) * (1 / (10 * (N : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg N)
    _ ≤ 1 / 10 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith

/-- All 9 union-bound terms in `adaptive_step_exists_full` sum to `≤ 9 / 10 < 1`. -/
theorem canonical_prob_ok (N quota b₀ bmax b_mult : ℕ) (V : Finset ℤ)
    (ε cap δ η_freq D_old δ_merge Δw Δr B : ℝ) (Δ_pair : ℕ → ℝ)
    (hquota : 1 ≤ quota) (hN : 1 ≤ N) (hB : 0 < B) (hD_old : 0 < D_old)
    (hη_freq : 0 < η_freq) (hcap0 : 0 ≤ cap) (hb0 : 1 ≤ b₀)
    -- Term 1 & 2
    (hT1 : 24 * (N : ℝ) ≤ (quota : ℝ) ^ 2)
    (hT2 : 24 * (N : ℝ) ≤ (ε * (quota : ℝ)) ^ 2)
    -- Term 3 & 4
    (hT3 : (N : ℝ) / (b₀ : ℝ) * ((N : ℝ) * cap) ^ 15 ≤ 1)
    (hNcap : (N : ℝ) * cap ≤ 1 / 20)
    (hb_ge : 10 ≤ b_mult)
    (hb_log : Real.log (10 * (N : ℝ) + 1) / Real.log 2 ≤ (b_mult : ℝ))
    -- Term 5, 6, 7
    (hT5 : Real.log (80 * (quota : ℝ) / η_freq + 1) ≤ (quota : ℝ) * δ ^ 2 / 8)
    (hT6 : ∀ T ∈ Icc quota (2 * quota),
      Real.log (20 * (quota : ℝ) * (V.card : ℝ) + 1) ≤ (Δ_pair T) ^ 2 / (2 * (T : ℝ) * (b_mult : ℝ) ^ 2))
    (hT7 : Real.log (20 * (quota : ℝ) * (V.card : ℝ) + 1) ≤ (quota : ℝ) * δ_merge ^ 2 / (2 * D_old ^ 2))
    -- Term 8 & 9
    (hT8 : 6 * (N : ℝ) * B ^ 2 ≤ Δw ^ 2)
    (hT9 : 6 * (N : ℝ) ≤ Δr ^ 2) :
    let η_emp :=
      (∑ c ∈ Icc b₀ bmax, (N.choose (16 * c) : ℝ) * ((16 * c).choose c : ℝ) * ((c : ℝ) * cap) ^ (15 * c)) +
      (N.choose (b_mult + 1) : ℝ) * cap ^ b_mult +
      (∑ T ∈ Icc quota (2 * quota), (4 * Real.exp (-(T : ℝ) * δ ^ 2 / 8)) / η_freq) +
      (∑ T ∈ Icc quota (2 * quota), (V.card : ℝ) * Real.exp (-(Δ_pair T) ^ 2 / (2 * (T : ℝ) * (b_mult : ℝ) ^ 2))) +
      (∑ T ∈ Icc quota (2 * quota), (V.card : ℝ) * Real.exp (-(T : ℝ) * δ_merge ^ 2 / (2 * D_old ^ 2)))
    Real.exp (-(quota : ℝ) ^ 2 / (8 * (N : ℝ))) +
    Real.exp (-(ε * (quota : ℝ) / 2) ^ 2 / (2 * (N : ℝ))) +
    (η_emp + (Real.exp (-Δw ^ 2 / (2 * (N : ℝ) * B ^ 2)) +
      Real.exp (-Δr ^ 2 / (2 * (N : ℝ))))) < 1 := by
  dsimp only
  have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hqp : (0 : ℝ) < (quota : ℝ) := by exact_mod_cast hquota
  have hcard_pref : ((Icc quota (2 * quota)).card : ℝ) ≤ 2 * (quota : ℝ) := by
    rw [Nat.card_Icc]
    have : 2 * quota + 1 - quota ≤ 2 * quota := by omega
    exact_mod_cast this
  have h1 : Real.exp (-(quota : ℝ) ^ 2 / (8 * (N : ℝ))) ≤ 1 / 10 := by
    refine (Real.exp_le_exp.2 ?_).trans exp_neg_three_le_tenth
    rw [div_le_iff₀ (by positivity)]; linarith
  have h2 : Real.exp (-(ε * (quota : ℝ) / 2) ^ 2 / (2 * (N : ℝ))) ≤ 1 / 10 := by
    refine (Real.exp_le_exp.2 ?_).trans exp_neg_three_le_tenth
    rw [div_le_iff₀ (by positivity)]
    have : (ε * (quota : ℝ) / 2) ^ 2 = (ε * (quota : ℝ)) ^ 2 / 4 := by ring
    linarith
  have h3 := occupancy_sum_le_tenth N b₀ bmax cap hb0 hcap0 hT3
  have h4 := multiplicity_le_tenth N b_mult cap hcap0 hNcap hb_ge hb_log
  have h5 : (∑ T ∈ Icc quota (2 * quota), (4 * Real.exp (-(T : ℝ) * δ ^ 2 / 8)) / η_freq) ≤ 1 / 10 := by
    have hterm : ∀ T ∈ Icc quota (2 * quota),
        (4 * Real.exp (-(T : ℝ) * δ ^ 2 / 8)) / η_freq ≤ 4 / (η_freq * (80 * (quota : ℝ) / η_freq + 1)) := by
      intro T hT
      have hqT : (quota : ℝ) ≤ (T : ℝ) := Nat.cast_le.2 (mem_Icc.1 hT).1
      have hexp_le : Real.exp (-(T : ℝ) * δ ^ 2 / 8) ≤ 1 / (80 * (quota : ℝ) / η_freq + 1) := by
        have harg : -((T : ℝ) * δ ^ 2 / 8) ≤ -Real.log (80 * (quota : ℝ) / η_freq + 1) := by
          have : (quota : ℝ) * δ ^ 2 / 8 ≤ (T : ℝ) * δ ^ 2 / 8 := by
            apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hqT (sq_nonneg δ)) (by norm_num)
          linarith
        calc
          Real.exp (-(T : ℝ) * δ ^ 2 / 8)
            = Real.exp (-((T : ℝ) * δ ^ 2 / 8)) := by congr 1; ring
          _ ≤ Real.exp (-Real.log (80 * (quota : ℝ) / η_freq + 1)) := Real.exp_le_exp.2 harg
          _ = 1 / (80 * (quota : ℝ) / η_freq + 1) := by
              rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
      calc
        (4 * Real.exp (-(T : ℝ) * δ ^ 2 / 8)) / η_freq
          ≤ (4 * (1 / (80 * (quota : ℝ) / η_freq + 1))) / η_freq :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) hη_freq.le
        _ = 4 / (η_freq * (80 * (quota : ℝ) / η_freq + 1)) := by field_simp [hη_freq.ne']
    calc
      (∑ T ∈ Icc quota (2 * quota), (4 * Real.exp (-(T : ℝ) * δ ^ 2 / 8)) / η_freq)
        ≤ ∑ _ ∈ Icc quota (2 * quota), (4 / (η_freq * (80 * (quota : ℝ) / η_freq + 1))) := sum_le_sum hterm
      _ = ((Icc quota (2 * quota)).card : ℝ) * (4 / (η_freq * (80 * (quota : ℝ) / η_freq + 1))) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * (quota : ℝ)) * (4 / (η_freq * (80 * (quota : ℝ) / η_freq + 1))) :=
          mul_le_mul_of_nonneg_right hcard_pref (by positivity)
      _ ≤ 1 / 10 := by
          have hden : 0 < η_freq * (80 * (quota : ℝ) / η_freq + 1) := by positivity
          have hrew : η_freq * (80 * (quota : ℝ) / η_freq + 1) = 80 * (quota : ℝ) + η_freq := by
            field_simp [hη_freq.ne']
          rw [mul_div_assoc', div_le_div_iff₀ hden (by norm_num)]
          linarith
  have h6 : (∑ T ∈ Icc quota (2 * quota),
      (V.card : ℝ) * Real.exp (-(Δ_pair T) ^ 2 / (2 * (T : ℝ) * (b_mult : ℝ) ^ 2))) ≤ 1 / 10 := by
    have hterm : ∀ T ∈ Icc quota (2 * quota),
        (V.card : ℝ) * Real.exp (-(Δ_pair T) ^ 2 / (2 * (T : ℝ) * (b_mult : ℝ) ^ 2)) ≤
          (V.card : ℝ) / (20 * (quota : ℝ) * (V.card : ℝ) + 1) := by
      intro T hT
      have harg : -((Δ_pair T) ^ 2 / (2 * (T : ℝ) * (b_mult : ℝ) ^ 2)) ≤
          -Real.log (20 * (quota : ℝ) * (V.card : ℝ) + 1) := by linarith [hT6 T hT]
      have hexp : Real.exp (-(Δ_pair T) ^ 2 / (2 * (T : ℝ) * (b_mult : ℝ) ^ 2)) ≤
          1 / (20 * (quota : ℝ) * (V.card : ℝ) + 1) := by
        calc
          Real.exp (-(Δ_pair T) ^ 2 / (2 * (T : ℝ) * (b_mult : ℝ) ^ 2))
            = Real.exp (-((Δ_pair T) ^ 2 / (2 * (T : ℝ) * (b_mult : ℝ) ^ 2))) := by congr 1; ring
          _ ≤ Real.exp (-Real.log (20 * (quota : ℝ) * (V.card : ℝ) + 1)) := Real.exp_le_exp.2 harg
          _ = 1 / (20 * (quota : ℝ) * (V.card : ℝ) + 1) := by
              rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
      calc
        (V.card : ℝ) * Real.exp (-(Δ_pair T) ^ 2 / (2 * (T : ℝ) * (b_mult : ℝ) ^ 2))
          ≤ (V.card : ℝ) * (1 / (20 * (quota : ℝ) * (V.card : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)
        _ = (V.card : ℝ) / (20 * (quota : ℝ) * (V.card : ℝ) + 1) := by ring
    calc
      (∑ T ∈ Icc quota (2 * quota),
          (V.card : ℝ) * Real.exp (-(Δ_pair T) ^ 2 / (2 * (T : ℝ) * (b_mult : ℝ) ^ 2)))
        ≤ ∑ _ ∈ Icc quota (2 * quota), ((V.card : ℝ) / (20 * (quota : ℝ) * (V.card : ℝ) + 1)) :=
          sum_le_sum hterm
      _ = ((Icc quota (2 * quota)).card : ℝ) * ((V.card : ℝ) / (20 * (quota : ℝ) * (V.card : ℝ) + 1)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * (quota : ℝ)) * ((V.card : ℝ) / (20 * (quota : ℝ) * (V.card : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hcard_pref (by positivity)
      _ ≤ 1 / 10 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
  have h7 : (∑ T ∈ Icc quota (2 * quota),
      (V.card : ℝ) * Real.exp (-(T : ℝ) * δ_merge ^ 2 / (2 * D_old ^ 2))) ≤ 1 / 10 := by
    have hterm : ∀ T ∈ Icc quota (2 * quota),
        (V.card : ℝ) * Real.exp (-(T : ℝ) * δ_merge ^ 2 / (2 * D_old ^ 2)) ≤
          (V.card : ℝ) / (20 * (quota : ℝ) * (V.card : ℝ) + 1) := by
      intro T hT
      have hqT : (quota : ℝ) ≤ (T : ℝ) := Nat.cast_le.2 (mem_Icc.1 hT).1
      have harg : -((T : ℝ) * δ_merge ^ 2 / (2 * D_old ^ 2)) ≤
          -Real.log (20 * (quota : ℝ) * (V.card : ℝ) + 1) := by
        have : (quota : ℝ) * δ_merge ^ 2 / (2 * D_old ^ 2) ≤ (T : ℝ) * δ_merge ^ 2 / (2 * D_old ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hqT (sq_nonneg δ_merge)) (by positivity)
        linarith
      have hexp : Real.exp (-(T : ℝ) * δ_merge ^ 2 / (2 * D_old ^ 2)) ≤
          1 / (20 * (quota : ℝ) * (V.card : ℝ) + 1) := by
        calc
          Real.exp (-(T : ℝ) * δ_merge ^ 2 / (2 * D_old ^ 2))
            = Real.exp (-((T : ℝ) * δ_merge ^ 2 / (2 * D_old ^ 2))) := by congr 1; ring
          _ ≤ Real.exp (-Real.log (20 * (quota : ℝ) * (V.card : ℝ) + 1)) := Real.exp_le_exp.2 harg
          _ = 1 / (20 * (quota : ℝ) * (V.card : ℝ) + 1) := by
              rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
      calc
        (V.card : ℝ) * Real.exp (-(T : ℝ) * δ_merge ^ 2 / (2 * D_old ^ 2))
          ≤ (V.card : ℝ) * (1 / (20 * (quota : ℝ) * (V.card : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)
        _ = (V.card : ℝ) / (20 * (quota : ℝ) * (V.card : ℝ) + 1) := by ring
    calc
      (∑ T ∈ Icc quota (2 * quota),
          (V.card : ℝ) * Real.exp (-(T : ℝ) * δ_merge ^ 2 / (2 * D_old ^ 2)))
        ≤ ∑ _ ∈ Icc quota (2 * quota), ((V.card : ℝ) / (20 * (quota : ℝ) * (V.card : ℝ) + 1)) :=
          sum_le_sum hterm
      _ = ((Icc quota (2 * quota)).card : ℝ) * ((V.card : ℝ) / (20 * (quota : ℝ) * (V.card : ℝ) + 1)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * (quota : ℝ)) * ((V.card : ℝ) / (20 * (quota : ℝ) * (V.card : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hcard_pref (by positivity)
      _ ≤ 1 / 10 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
  have h8 : Real.exp (-Δw ^ 2 / (2 * (N : ℝ) * B ^ 2)) ≤ 1 / 10 := by
    refine (Real.exp_le_exp.2 ?_).trans exp_neg_three_le_tenth
    rw [div_le_iff₀ (by positivity)]; linarith
  have h9 : Real.exp (-Δr ^ 2 / (2 * (N : ℝ))) ≤ 1 / 10 := by
    refine (Real.exp_le_exp.2 ?_).trans exp_neg_three_le_tenth
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith

end
end MultiplicationBudget.RollingFourier
