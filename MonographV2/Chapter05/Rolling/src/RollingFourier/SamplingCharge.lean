module
public import RollingFourier.GlobalRollingCost
public import RollingFourier.WindowRatio
public import RollingFourier.Schedule
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset
noncomputable section

/-- Pool size W_j = ceil(K * L^(1 / (32 * sqrt j))) from ROLLING-POOLS §2. -/
def poolSize (K L : ℝ) (j : ℕ) : ℕ :=
  ⌈K * L ^ (1 / (32 * Real.sqrt (j : ℝ)))⌉₊

lemma poolSize_le_two_mul (K L : ℝ) (j : ℕ) (hK : 1 ≤ K) (hL : 1 ≤ L) (hj : 1 ≤ j) :
    (poolSize K L j : ℝ) ≤ 2 * K * L ^ (1 / (32 * Real.sqrt (j : ℝ))) := by
  unfold poolSize
  have hsq : 0 ≤ Real.sqrt (j : ℝ) := Real.sqrt_nonneg _
  have hexp : 0 ≤ 1 / (32 * Real.sqrt (j : ℝ)) := by positivity
  have hpow : 1 ≤ L ^ (1 / (32 * Real.sqrt (j : ℝ))) := Real.one_le_rpow hL hexp
  have h1 : 1 ≤ K * L ^ (1 / (32 * Real.sqrt (j : ℝ))) := by nlinarith
  have hceil : (⌈K * L ^ (1 / (32 * Real.sqrt (j : ℝ)))⌉₊ : ℝ) ≤
      K * L ^ (1 / (32 * Real.sqrt (j : ℝ))) + 1 :=
    (Nat.ceil_lt_add_one (by linarith)).le
  linarith

lemma poolSize_le_base (K L : ℝ) (j : ℕ) (hK : 1 ≤ K) (hL : 1 ≤ L) (hj : 1 ≤ j) :
    (poolSize K L j : ℝ) ≤ 2 * K * L ^ (1 / 32 : ℝ) := by
  have h1 := poolSize_le_two_mul K L j hK hL hj
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hsq1 : (1 : ℝ) ≤ Real.sqrt (j : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hj1
  have hexp : 1 / (32 * Real.sqrt (j : ℝ)) ≤ 1 / 32 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hpow : L ^ (1 / (32 * Real.sqrt (j : ℝ))) ≤ L ^ (1 / 32 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL hexp
  have hK0 : 0 ≤ K := by linarith
  exact h1.trans (by nlinarith)

lemma poolSize_ge (K L : ℝ) (j : ℕ) :
    K * L ^ (1 / (32 * Real.sqrt (j : ℝ))) ≤ (poolSize K L j : ℝ) :=
  Nat.le_ceil _

lemma log_div_log2_le_rpow (L : ℝ) (hL : 1 ≤ L) :
    Real.log L / Real.log 2 ≤ 107 * L ^ (3 / 160 : ℝ) := by
  have hLp : 0 < L := by linarith
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hy : 0 < L ^ (3 / 160 : ℝ) := Real.rpow_pos_of_pos hLp _
  have hln_y : Real.log (L ^ (3 / 160 : ℝ)) ≤ L ^ (3 / 160 : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hy]
  rw [Real.log_rpow hLp] at hln_y
  have hlnL : Real.log L ≤ (160 / 3 : ℝ) * L ^ (3 / 160 : ℝ) := by linarith
  have hlog2_pos : 0 < Real.log 2 := by linarith
  rw [div_le_iff₀ hlog2_pos]
  nlinarith [Real.rpow_nonneg hLp.le (3 / 160 : ℝ)]

/-- Lemma (1) Part 5: Total sampling gates in a preparation of scale L
with depth d <= 3 * log2 L is O(K * L^(1/20)), explicitly <= 644 * K * L^(1/20). -/
theorem prep_sampling_gates_total (K L : ℝ) (d : ℕ)
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hd : (d : ℝ) ≤ 3 * (Real.log L / Real.log 2)) :
    (∑ j ∈ Icc 1 (d + 1), (poolSize K L j : ℝ)) ≤ 644 * K * L ^ (1 / 20 : ℝ) := by
  have hLp : 0 < L := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hterm : ∀ j ∈ Icc 1 (d + 1), (poolSize K L j : ℝ) ≤ 2 * K * L ^ (1 / 32 : ℝ) := by
    intro j hj
    exact poolSize_le_base K L j hK hL (mem_Icc.1 hj).1
  have hsum : (∑ j ∈ Icc 1 (d + 1), (poolSize K L j : ℝ)) ≤
      ((d + 1 : ℕ) : ℝ) * (2 * K * L ^ (1 / 32 : ℝ)) := by
    calc
      _ ≤ ∑ _ ∈ Icc 1 (d + 1), (2 * K * L ^ (1 / 32 : ℝ)) := sum_le_sum hterm
      _ = ((Icc 1 (d + 1)).card : ℝ) * (2 * K * L ^ (1 / 32 : ℝ)) := by
        rw [sum_const, nsmul_eq_mul]
      _ = ((d + 1 : ℕ) : ℝ) * (2 * K * L ^ (1 / 32 : ℝ)) := by
        rw [Nat.card_Icc]; simp
  have hd1 : ((d + 1 : ℕ) : ℝ) ≤ 322 * L ^ (3 / 160 : ℝ) := by
    have hlog := log_div_log2_le_rpow L hL
    have h1 : (1 : ℝ) ≤ L ^ (3 / 160 : ℝ) := Real.one_le_rpow hL (by norm_num)
    push_cast
    linarith
  have hpow : L ^ (3 / 160 : ℝ) * L ^ (1 / 32 : ℝ) = L ^ (1 / 20 : ℝ) := by
    rw [← Real.rpow_add hLp]
    norm_num
  calc
    _ ≤ ((d + 1 : ℕ) : ℝ) * (2 * K * L ^ (1 / 32 : ℝ)) := hsum
    _ ≤ (322 * L ^ (3 / 160 : ℝ)) * (2 * K * L ^ (1 / 32 : ℝ)) :=
      mul_le_mul_of_nonneg_right hd1 (by positivity)
    _ = 644 * K * (L ^ (3 / 160 : ℝ) * L ^ (1 / 32 : ℝ)) := by ring
    _ = 644 * K * L ^ (1 / 20 : ℝ) := by rw [hpow]

/-- Ratio W_j / W_{j-1} for j >= 2, allowing the factor-of-2 merge cushion Wold >= W_{j-1}/2. -/
lemma poolSize_ratio_ge_two (K L Wold : ℝ) (j : ℕ)
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hj : 2 ≤ j)
    (hWold : (poolSize K L (j - 1) : ℝ) / 2 ≤ Wold) :
    (poolSize K L j : ℝ) / Wold ≤
      4 * (2 : ℝ) ^ (-((Real.log L / Real.log 2) / (64 * (j : ℝ) ^ (3 / 2 : ℝ)))) := by
  have hLp : 0 < L := by linarith
  have hKp : 0 < K := by linarith
  have hj1 : 1 ≤ j := by omega
  have hjR : (1 : ℝ) < j := by exact_mod_cast (show 1 < j by omega)
  have hnum := poolSize_le_two_mul K L j hK hL hj1
  have hden0 : 0 < K * L ^ (1 / (32 * Real.sqrt ((j - 1 : ℕ) : ℝ))) := by positivity
  have hden : K * L ^ (1 / (32 * Real.sqrt ((j - 1 : ℕ) : ℝ))) / 2 ≤ Wold :=
    (div_le_div_of_nonneg_right (poolSize_ge K L (j - 1)) (by norm_num)).trans hWold
  have hWold_pos : 0 < Wold := (by positivity : 0 < K * L ^ (1 / (32 * Real.sqrt ((j - 1 : ℕ) : ℝ))) / 2).trans_le hden
  have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub hj1, Nat.cast_one]
  have hgap := inverse_sqrt_gap (j : ℝ) hjR
  have hexp_le : 1 / (32 * Real.sqrt (j : ℝ)) - 1 / (32 * Real.sqrt ((j - 1 : ℕ) : ℝ)) ≤
      -(1 / (64 * (j : ℝ) ^ (3 / 2 : ℝ))) := by
    rw [hcast]
    have h32 : 1 / (32 * Real.sqrt ((j : ℝ) - 1)) - 1 / (32 * Real.sqrt (j : ℝ)) =
        (1 / Real.sqrt ((j : ℝ) - 1) - 1 / Real.sqrt (j : ℝ)) / 32 := by ring
    have h64 : 1 / (64 * (j : ℝ) ^ (3 / 2 : ℝ)) = (1 / (2 * (j : ℝ) ^ (3 / 2 : ℝ))) / 32 := by ring
    linarith [div_le_div_of_nonneg_right hgap (by norm_num : (0 : ℝ) ≤ 32)]
  have hquot : (poolSize K L j : ℝ) / Wold ≤
      4 * L ^ (1 / (32 * Real.sqrt (j : ℝ)) - 1 / (32 * Real.sqrt ((j - 1 : ℕ) : ℝ))) := by
    rw [Real.rpow_sub hLp]
    calc
      _ ≤ (2 * K * L ^ (1 / (32 * Real.sqrt (j : ℝ)))) /
          (K * L ^ (1 / (32 * Real.sqrt ((j - 1 : ℕ) : ℝ))) / 2) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 4 * (L ^ (1 / (32 * Real.sqrt (j : ℝ))) /
          L ^ (1 / (32 * Real.sqrt ((j - 1 : ℕ) : ℝ)))) := by
        field_simp [hKp.ne']
        ring
  refine hquot.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hLpow : L ^ (1 / (32 * Real.sqrt (j : ℝ)) - 1 / (32 * Real.sqrt ((j - 1 : ℕ) : ℝ))) ≤
      L ^ (-(1 / (64 * (j : ℝ) ^ (3 / 2 : ℝ)))) :=
    Real.rpow_le_rpow_of_exponent_le hL hexp_le
  refine hLpow.trans_eq ?_
  rw [Real.rpow_def_of_pos hLp, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  field_simp [hl2]

/-- Threshold parameter `θ_j = max(L^(-1/12), u^4 * 2^(-j/2) * (K / W_{j-1}))` from `ROLLING-POOLS.md` §2 (2). -/
def thetaLevel (K L Wold : ℝ) (j : ℕ) : ℝ :=
  let u := Real.log L / Real.log 2
  max (L ^ (-1 / 12 : ℝ)) (u ^ 4 * (2 : ℝ) ^ (-(j : ℝ) / 2) * (K / Wold))

lemma thetaLevel_pos (K L Wold : ℝ) (j : ℕ) (hL : 0 < L) : 0 < thetaLevel K L Wold j := by
  unfold thetaLevel
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos hL _) (le_max_left _ _)

/-- Non-deficient level j >= 2 charge bound: theta_j * W_j / K <= 2*L^(-5/96) + 4*u^4*2^(-u^(2/5)/64). -/
theorem nondeficient_level_charge_ge_two (K L Wold : ℝ) (j : ℕ)
    (hK : 1 ≤ K) (hL : 2 ≤ L) (hj : 2 ≤ j)
    (hWold : (poolSize K L (j - 1) : ℝ) / 2 ≤ Wold) :
    let u := Real.log L / Real.log 2
    let θ := max (L ^ (-1 / 12 : ℝ)) (u ^ 4 * (2 : ℝ) ^ (-(j : ℝ) / 2) * (K / Wold))
    θ * ((poolSize K L j : ℝ) / K) ≤
      2 * L ^ (-5 / 96 : ℝ) + 4 * u ^ 4 * (2 : ℝ) ^ (-(u ^ (2 / 5 : ℝ) / 64)) := by
  intro u θ
  have hL1 : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hKp : 0 < K := by linarith
  have hj1 : 1 ≤ j := by omega
  have hu : 0 < u := div_pos (Real.log_pos (by linarith)) (Real.log_pos (by norm_num))
  have hθ_le : θ ≤ L ^ (-1 / 12 : ℝ) + u ^ 4 * (2 : ℝ) ^ (-(j : ℝ) / 2) * (K / Wold) := by
    apply max_le
    · linarith [show 0 ≤ u ^ 4 * (2 : ℝ) ^ (-(j : ℝ) / 2) * (K / Wold) by
        have hWold_pos : 0 < Wold :=
          (by positivity : 0 < K * L ^ (1 / (32 * Real.sqrt ((j - 1 : ℕ) : ℝ))) / 2).trans_le
            ((div_le_div_of_nonneg_right (poolSize_ge K L (j - 1)) (by norm_num)).trans hWold)
        positivity]
    · linarith [Real.rpow_nonneg hLp.le (-1 / 12 : ℝ)]
  have hterm1 : L ^ (-1 / 12 : ℝ) * ((poolSize K L j : ℝ) / K) ≤ 2 * L ^ (-5 / 96 : ℝ) := by
    have hbase := poolSize_le_base K L j hK hL1 hj1
    have hdiv : (poolSize K L j : ℝ) / K ≤ 2 * L ^ (1 / 32 : ℝ) := by
      rw [div_le_iff₀ hKp]
      linarith
    calc
      _ ≤ L ^ (-1 / 12 : ℝ) * (2 * L ^ (1 / 32 : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = 2 * (L ^ (-1 / 12 : ℝ) * L ^ (1 / 32 : ℝ)) := by ring
      _ = 2 * L ^ (-5 / 96 : ℝ) := by
        rw [← Real.rpow_add hLp]; norm_num
  have hterm2 : u ^ 4 * (2 : ℝ) ^ (-(j : ℝ) / 2) * (K / Wold) * ((poolSize K L j : ℝ) / K) ≤
      4 * u ^ 4 * (2 : ℝ) ^ (-(u ^ (2 / 5 : ℝ) / 64)) := by
    have hratio := poolSize_ratio_ge_two K L Wold j hK hL1 hj hWold
    have hcancel : (K / Wold) * ((poolSize K L j : ℝ) / K) = (poolSize K L j : ℝ) / Wold := by
      field_simp [hKp.ne']
    rw [mul_assoc, hcancel]
    have h1 : u ^ 4 * (2 : ℝ) ^ (-(j : ℝ) / 2) * ((poolSize K L j : ℝ) / Wold) ≤
        u ^ 4 * (2 : ℝ) ^ (-(j : ℝ) / 2) *
          (4 * (2 : ℝ) ^ (-(u / (64 * (j : ℝ) ^ (3 / 2 : ℝ))))) :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    refine h1.trans ?_
    have hcomb : (2 : ℝ) ^ (-(j : ℝ) / 2) * (2 : ℝ) ^ (-(u / (64 * (j : ℝ) ^ (3 / 2 : ℝ)))) =
        (2 : ℝ) ^ (-((j : ℝ) / 2 + u / (64 * (j : ℝ) ^ (3 / 2 : ℝ)))) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    have hexp := window_exponent_lower u (j : ℝ) hu (by positivity)
    have hpow : (2 : ℝ) ^ (-((j : ℝ) / 2 + u / (64 * (j : ℝ) ^ (3 / 2 : ℝ)))) ≤
        (2 : ℝ) ^ (-(u ^ (2 / 5 : ℝ) / 64)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc
      _ = 4 * u ^ 4 * ((2 : ℝ) ^ (-(j : ℝ) / 2) *
            (2 : ℝ) ^ (-(u / (64 * (j : ℝ) ^ (3 / 2 : ℝ))))) := by ring
      _ = 4 * u ^ 4 * (2 : ℝ) ^ (-((j : ℝ) / 2 + u / (64 * (j : ℝ) ^ (3 / 2 : ℝ)))) := by
        rw [hcomb]
      _ ≤ 4 * u ^ 4 * (2 : ℝ) ^ (-(u ^ (2 / 5 : ℝ) / 64)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
  have hmul := mul_le_mul_of_nonneg_right hθ_le (by positivity : 0 ≤ (poolSize K L j : ℝ) / K)
  rw [add_mul] at hmul
  linarith

/-- Non-deficient level j = 1 charge bound with W_0 = L * K / 2. -/
theorem nondeficient_level_charge_one (K L : ℝ) (hK : 1 ≤ K) (hL : 2 ≤ L) :
    let u := Real.log L / Real.log 2
    let θ := max (L ^ (-1 / 12 : ℝ)) (u ^ 4 * (2 : ℝ) ^ (-(1 : ℝ) / 2) * (K / (L * K / 2)))
    θ * ((poolSize K L 1 : ℝ) / K) ≤
      2 * L ^ (-5 / 96 : ℝ) + 4 * u ^ 4 * L ^ (-31 / 32 : ℝ) := by
  intro u θ
  have hL1 : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hKp : 0 < K := by linarith
  have hu : 0 ≤ u := div_nonneg (Real.log_nonneg hL1) (Real.log_nonneg (by norm_num))
  have hθ_le : θ ≤ L ^ (-1 / 12 : ℝ) + u ^ 4 * (2 : ℝ) ^ (-(1 : ℝ) / 2) * (K / (L * K / 2)) := by
    apply max_le <;> linarith [Real.rpow_nonneg hLp.le (-1 / 12 : ℝ),
      show 0 ≤ u ^ 4 * (2 : ℝ) ^ (-(1 : ℝ) / 2) * (K / (L * K / 2)) by positivity]
  have hdiv : (poolSize K L 1 : ℝ) / K ≤ 2 * L ^ (1 / 32 : ℝ) := by
    rw [div_le_iff₀ hKp]
    linarith [poolSize_le_base K L 1 hK hL1 le_rfl]
  have hterm1 : L ^ (-1 / 12 : ℝ) * ((poolSize K L 1 : ℝ) / K) ≤ 2 * L ^ (-5 / 96 : ℝ) := by
    calc
      _ ≤ L ^ (-1 / 12 : ℝ) * (2 * L ^ (1 / 32 : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = 2 * (L ^ (-1 / 12 : ℝ) * L ^ (1 / 32 : ℝ)) := by ring
      _ = 2 * L ^ (-5 / 96 : ℝ) := by rw [← Real.rpow_add hLp]; norm_num
  have hpow2 : (2 : ℝ) ^ (-(1 : ℝ) / 2) ≤ 1 := by
    calc
      _ ≤ (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 1 := Real.rpow_zero _
  have hterm2 : u ^ 4 * (2 : ℝ) ^ (-(1 : ℝ) / 2) * (K / (L * K / 2)) * ((poolSize K L 1 : ℝ) / K) ≤
      4 * u ^ 4 * L ^ (-31 / 32 : ℝ) := by
    have hsimp : (K / (L * K / 2)) * ((poolSize K L 1 : ℝ) / K) =
        2 * ((poolSize K L 1 : ℝ) / K) / L := by
      field_simp [hKp.ne', hLp.ne']
    rw [mul_assoc, hsimp]
    calc
      _ ≤ u ^ 4 * 1 * (2 * (2 * L ^ (1 / 32 : ℝ)) / L) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hpow2 (by positivity))
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (by norm_num)) hLp.le)
          (by positivity) (by positivity)
      _ = 4 * u ^ 4 * (L ^ (1 / 32 : ℝ) * L ^ (-1 : ℝ)) := by
        rw [Real.rpow_neg_one]; ring
      _ = 4 * u ^ 4 * L ^ (-31 / 32 : ℝ) := by
        rw [← Real.rpow_add hLp]; norm_num
  have hmul := mul_le_mul_of_nonneg_right hθ_le (by positivity : 0 ≤ (poolSize K L 1 : ℝ) / K)
  rw [add_mul] at hmul
  linarith

/-- Elementary stretched-exponential decay: u^5 * 2^(-u^(2/5)/64) <= C / u^2 for all u >= 1. -/
theorem stretched_exp_inv_sq :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 1 ≤ u →
      u ^ 5 * (2 : ℝ) ^ (-(u ^ (2 / 5 : ℝ) / 64)) ≤ C / u ^ 2 := by
  let c : ℝ := Real.log 2 / 64
  have hc : 0 < c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  refine ⟨(Nat.factorial 18 : ℝ) / c ^ 18, by positivity, ?_⟩
  intro u hu
  have hup : 0 < u := by linarith
  let t : ℝ := c * u ^ (2 / 5 : ℝ)
  have ht : 0 ≤ t := by positivity
  have hexp : t ^ 18 / (Nat.factorial 18 : ℝ) ≤ Real.exp t :=
    Real.pow_div_factorial_le_exp t ht 18
  have hpow2 : (2 : ℝ) ^ (-(u ^ (2 / 5 : ℝ) / 64)) = (Real.exp t)⁻¹ := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg]
    congr 1
    dsimp [t, c]
    ring
  rw [hpow2]
  have ht_pos : 0 < t := by positivity
  have hinv : (Real.exp t)⁻¹ ≤ (Nat.factorial 18 : ℝ) / t ^ 18 := by
    rw [inv_le_comm₀ (Real.exp_pos t) (by positivity), inv_div]
    exact hexp
  have ht18 : t ^ 18 = c ^ 18 * u ^ (36 / 5 : ℝ) := by
    dsimp [t]
    rw [mul_pow, ← Real.rpow_mul_natCast hup.le]
    norm_num
  have hu7 : u ^ (7 : ℝ) ≤ u ^ (36 / 5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hu (by norm_num)
  have hu7' : u ^ 7 ≤ u ^ (36 / 5 : ℝ) := by
    simpa [Real.rpow_natCast] using hu7
  calc
    u ^ 5 * (Real.exp t)⁻¹
      ≤ u ^ 5 * ((Nat.factorial 18 : ℝ) / t ^ 18) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = u ^ 5 * ((Nat.factorial 18 : ℝ) / (c ^ 18 * u ^ (36 / 5 : ℝ))) := by rw [ht18]
    _ ≤ u ^ 5 * ((Nat.factorial 18 : ℝ) / (c ^ 18 * u ^ 7)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hu7' (by positivity)
    _ = ((Nat.factorial 18 : ℝ) / c ^ 18) / u ^ 2 := by
        field_simp [hup.ne', hc.ne']

/-- Summing 1 / u_i^2 over scales L_1 >= (3/2) L_2 >= ... >= L_g >= 2 is bounded by an absolute constant. -/
theorem geometric_log_inv_sq_sum (L : ℕ → ℝ) (g : ℕ)
    (hbase : ∀ i ∈ Icc 1 g, 2 ≤ L i)
    (hstep : ∀ i, 1 ≤ i → i < g → (3 / 2 : ℝ) * L (i + 1) ≤ L i) :
    (∑ i ∈ Icc 1 g, 1 / (Real.log (L i) / Real.log 2) ^ 2) ≤ 9 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog32 : (1 / 2 : ℝ) ≤ Real.log (3 / 2 : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2]
    have h2 : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ 2 := by norm_num
    have hln := Real.log_le_log (by norm_num) h2
    rw [Real.log_pow] at hln
    push_cast at hln
    linarith
  have hu_step : ∀ k, 1 ≤ k → k < g →
      Real.log (L (k + 1)) / Real.log 2 + 1 / 2 ≤ Real.log (L k) / Real.log 2 := by
    intro k hk1 hkg
    have hLk1 : 0 < L (k + 1) := by linarith [hbase (k + 1) (mem_Icc.2 ⟨by omega, by omega⟩)]
    have hln := Real.log_le_log (by positivity) (hstep k hk1 hkg)
    rw [Real.log_mul (by norm_num) hLk1.ne'] at hln
    have hdiv := div_le_div_of_nonneg_right hln hlog2.le
    rw [add_div] at hdiv
    linarith
  have hu_lower : ∀ i ∈ Icc 1 g, (1 : ℝ) + ((g - i : ℕ) : ℝ) / 2 ≤ Real.log (L i) / Real.log 2 := by
    intro i hi
    obtain ⟨hi1, hig⟩ := mem_Icc.1 hi
    obtain ⟨m, hm⟩ : ∃ m, g - i = m := ⟨g - i, rfl⟩
    rw [hm]
    induction m generalizing i with
    | zero =>
      have : i = g := by omega
      subst this
      have hLg := hbase i (mem_Icc.2 ⟨hi1, le_rfl⟩)
      have hln : Real.log 2 ≤ Real.log (L i) := Real.log_le_log (by norm_num) hLg
      have h1 : 1 ≤ Real.log (L i) / Real.log 2 := (one_le_div hlog2).2 hln
      simpa using h1
    | succ m ih =>
      have hlt : i < g := by omega
      have hnext := ih (i + 1) (mem_Icc.2 ⟨by omega, by omega⟩) (by omega) (by omega) (by omega)
      have hst := hu_step i hi1 hlt
      push_cast
      linarith
  have hterm : ∀ i ∈ Icc 1 g,
      1 / (Real.log (L i) / Real.log 2) ^ 2 ≤ 4 / ((g - i + 1 : ℕ) : ℝ) ^ 2 := by
    intro i hi
    have hlo := hu_lower i hi
    have hpos : (0 : ℝ) < ((g - i + 1 : ℕ) : ℝ) / 2 := by positivity
    have hhalf : ((g - i + 1 : ℕ) : ℝ) / 2 ≤ Real.log (L i) / Real.log 2 := by
      push_cast; linarith
    have hsq : (((g - i + 1 : ℕ) : ℝ) / 2) ^ 2 ≤ (Real.log (L i) / Real.log 2) ^ 2 :=
      pow_le_pow_left₀ hpos.le hhalf 2
    calc
      1 / (Real.log (L i) / Real.log 2) ^ 2
        ≤ 1 / (((g - i + 1 : ℕ) : ℝ) / 2) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
      _ = 4 / ((g - i + 1 : ℕ) : ℝ) ^ 2 := by field_simp; ring
  calc
    (∑ i ∈ Icc 1 g, 1 / (Real.log (L i) / Real.log 2) ^ 2)
      ≤ ∑ i ∈ Icc 1 g, 4 / ((g - i + 1 : ℕ) : ℝ) ^ 2 := sum_le_sum hterm
    _ = 4 * ∑ i ∈ Icc 1 g, (((g - i + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        rw [div_eq_mul_inv]
    _ = 4 * ∑ k ∈ Ioo 0 (g + 1), ((k : ℝ) ^ 2)⁻¹ := by
        congr 1
        refine sum_bij (fun i _ => g - i + 1) ?_ ?_ ?_ ?_
        · intro i hi
          obtain ⟨h1, h2⟩ := mem_Icc.1 hi
          exact mem_Ioo.2 ⟨by omega, by omega⟩
        · intro i₁ hi₁ i₂ hi₂ heq
          obtain ⟨_, h21⟩ := mem_Icc.1 hi₁
          obtain ⟨_, h22⟩ := mem_Icc.1 hi₂
          omega
        · intro k hk
          obtain ⟨h1, h2⟩ := mem_Ioo.1 hk
          exact ⟨g + 1 - k, mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
        · intro i _; rfl
    _ ≤ 4 * 2 := mul_le_mul_of_nonneg_left (by simpa using (sum_Ioo_inv_sq_le (α := ℝ) 0 (g + 1))) (by norm_num)
    _ ≤ 9 := by norm_num

/-- Absolute universal sampling-charge constant `absCJ : ℝ` (independent of all scale/route parameters). -/
def absCJ : ℝ :=
  max (644 / (1 - (2 / 3 : ℝ) ^ (1 / 30 : ℝ)) + 288 * Classical.choose stretched_exp_inv_sq)
      (1288 / (1 - (2 / 3 : ℝ) ^ (1 / 20 : ℝ)))

lemma absCJ_nonneg : 0 ≤ absCJ := by
  unfold absCJ
  apply le_max_of_le_left
  have hCs : 0 ≤ Classical.choose stretched_exp_inv_sq := (Classical.choose_spec stretched_exp_inv_sq).1
  have hden : 0 < 1 - (2 / 3 : ℝ) ^ (1 / 30 : ℝ) :=
    sub_pos.2 (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num))
  positivity

theorem total_sampling_charge_bound_abs (K Z : ℝ) (g : ℕ) (L : ℕ → ℝ) (_d : ℕ → ℕ)
    (J_good J_def : ℕ → ℝ)
    (_hK : 1 ≤ K) (hZ : 1 ≤ Z)
    (hbase : ∀ i ∈ Icc 1 g, 2 ≤ L i)
    (hstep : ∀ i, 1 ≤ i → i < g → (3 / 2 : ℝ) * L (i + 1) ≤ L i)
    (hgood_bound : ∀ i ∈ Icc 1 g,
      J_good i ≤ 644 * (L i) ^ (-1 / 30 : ℝ) +
        16 * ((Real.log (L i) / Real.log 2) ^ 5 + 1) *
          (2 : ℝ) ^ (-((Real.log (L i) / Real.log 2) ^ (2 / 5 : ℝ) / 64)))
    (hdef_zero : ∀ i ∈ Icc 1 g, Z < L i → J_def i ≤ 0)
    (hdef_bound : ∀ i ∈ Icc 1 g, L i ≤ Z → J_def i ≤ 1288 * (L i) ^ (1 / 20 : ℝ)) :
    (∑ i ∈ Icc 1 g, (J_good i + J_def i)) ≤ absCJ * (1 + Z ^ (1 / 20 : ℝ)) := by
  let Cs := Classical.choose stretched_exp_inv_sq
  have hCs : 0 ≤ Cs := (Classical.choose_spec stretched_exp_inv_sq).1
  have hstretched := (Classical.choose_spec stretched_exp_inv_sq).2
  have hgeom_good : (∑ i ∈ Icc 1 g, (L i) ^ (-1 / 30 : ℝ)) ≤
      1 / (1 - (2 / 3 : ℝ) ^ (1 / 30 : ℝ)) := by
    have hpos : ∀ i ∈ Icc 1 g, 0 < L i := fun i hi => by linarith [hbase i hi]
    -- Reindex from smallest scale L_g upward: L(g - k) >= (3/2)^k * L_g >= (3/2)^k
    let a : ℕ → ℝ := fun k => if hk : k < g then (L (g - k)) ^ (-1 / 30 : ℝ) else 0
    have ha0 : a 0 ≤ 1 := by
      by_cases hg : 0 < g
      · simp only [a, hg, ↓reduceDIte, Nat.sub_zero]
        calc
          (L g) ^ (-1 / 30 : ℝ) ≤ (1 : ℝ) ^ (-1 / 30 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hbase g (mem_Icc.2 ⟨hg, le_rfl⟩)]) (by norm_num)
          _ = 1 := Real.one_rpow _
      · simp [a, hg]
    have hsum_eq : (∑ i ∈ Icc 1 g, (L i) ^ (-1 / 30 : ℝ)) = ∑ k ∈ range g, a k := by
      refine sum_bij (fun i _ => g - i) ?_ ?_ ?_ ?_
      · intro i hi; obtain ⟨h1, h2⟩ := mem_Icc.1 hi; exact mem_range.2 (by omega)
      · intro i₁ hi₁ i₂ hi₂ heq; obtain ⟨_, h21⟩ := mem_Icc.1 hi₁; obtain ⟨_, h22⟩ := mem_Icc.1 hi₂; omega
      · intro k hk; have hkg := mem_range.1 hk
        exact ⟨g - k, mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        obtain ⟨h1, h2⟩ := mem_Icc.1 hi
        have hlt : g - i < g := by omega
        simp only [a, hlt, ↓reduceDIte, show g - (g - i) = i by omega]
    rw [hsum_eq]
    have hstep_a : ∀ k, a (k + 1) ≤ (2 / 3 : ℝ) ^ (1 / 30 : ℝ) * a k := by
      intro k
      by_cases hk1 : k + 1 < g
      · have hk : k < g := by omega
        simp only [a, hk1, hk, ↓reduceDIte]
        have hidx1 : 1 ≤ g - (k + 1) := by omega
        have hidx2 : g - (k + 1) < g := by omega
        have hnext : g - (k + 1) + 1 = g - k := by omega
        have hL_step := hstep (g - (k + 1)) hidx1 hidx2
        rw [hnext] at hL_step
        have hLpos : 0 < L (g - k) := hpos (g - k) (mem_Icc.2 ⟨by omega, by omega⟩)
        calc
          (L (g - (k + 1))) ^ (-1 / 30 : ℝ)
            ≤ ((3 / 2 : ℝ) * L (g - k)) ^ (-1 / 30 : ℝ) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hL_step (by norm_num)
          _ = (3 / 2 : ℝ) ^ (-1 / 30 : ℝ) * (L (g - k)) ^ (-1 / 30 : ℝ) :=
              Real.mul_rpow (by norm_num) hLpos.le
          _ = (2 / 3 : ℝ) ^ (1 / 30 : ℝ) * (L (g - k)) ^ (-1 / 30 : ℝ) := by
              congr 1
              rw [show (3 / 2 : ℝ) = (2 / 3 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
                ← Real.rpow_neg (by norm_num)]
              norm_num
      · simp only [a, hk1, ↓reduceDIte]
        by_cases hk : k < g
        · simp only [hk, ↓reduceDIte]
          have hL0 : 0 ≤ L (g - k) := by linarith [hbase (g - k) (mem_Icc.2 ⟨by omega, by omega⟩)]
          positivity
        · simp [hk]
    have h0nonneg : 0 ≤ a 0 := by
      by_cases hg : 0 < g
      · simp only [a, hg, ↓reduceDIte, Nat.sub_zero]
        have hL0 : 0 ≤ L g := by linarith [hbase g (mem_Icc.2 ⟨by omega, le_rfl⟩)]
        positivity
      · simp [a, hg]
    have hgc := geometric_charge a g ((2 / 3 : ℝ) ^ (1 / 30 : ℝ)) h0nonneg (by positivity)
      (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)) hstep_a
    have hden_pos : 0 < 1 - (2 / 3 : ℝ) ^ (1 / 30 : ℝ) :=
      sub_pos.2 (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num))
    exact hgc.trans (div_le_div_of_nonneg_right ha0 hden_pos.le)
  have hstr_sum : (∑ i ∈ Icc 1 g,
      ((Real.log (L i) / Real.log 2) ^ 5 + 1) *
        (2 : ℝ) ^ (-((Real.log (L i) / Real.log 2) ^ (2 / 5 : ℝ) / 64))) ≤ 18 * Cs := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    calc
      _ ≤ ∑ i ∈ Icc 1 g, 2 * (Cs / (Real.log (L i) / Real.log 2) ^ 2) := by
        apply sum_le_sum
        intro i hi
        have hu1 : 1 ≤ Real.log (L i) / Real.log 2 :=
          (one_le_div hlog2).2 (Real.log_le_log (by norm_num) (hbase i hi))
        have h1 : (Real.log (L i) / Real.log 2) ^ 5 + 1 ≤
            2 * (Real.log (L i) / Real.log 2) ^ 5 := by
          have : 1 ≤ (Real.log (L i) / Real.log 2) ^ 5 := one_le_pow₀ hu1
          linarith
        calc
          _ ≤ 2 * (Real.log (L i) / Real.log 2) ^ 5 *
                (2 : ℝ) ^ (-((Real.log (L i) / Real.log 2) ^ (2 / 5 : ℝ) / 64)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 2 * ((Real.log (L i) / Real.log 2) ^ 5 *
                (2 : ℝ) ^ (-((Real.log (L i) / Real.log 2) ^ (2 / 5 : ℝ) / 64))) := by ring
          _ ≤ 2 * (Cs / (Real.log (L i) / Real.log 2) ^ 2) :=
            mul_le_mul_of_nonneg_left (hstretched _ hu1) (by norm_num)
      _ = 2 * Cs * ∑ i ∈ Icc 1 g, 1 / (Real.log (L i) / Real.log 2) ^ 2 := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _; ring
      _ ≤ 2 * Cs * 9 := mul_le_mul_of_nonneg_left (geometric_log_inv_sq_sum L g hbase hstep) (by positivity)
      _ = 18 * Cs := by ring
  -- Deficient scales sum
  have hdef_sum : (∑ i ∈ Icc 1 g, J_def i) ≤
      1288 / (1 - (2 / 3 : ℝ) ^ (1 / 20 : ℝ)) * Z ^ (1 / 20 : ℝ) := by
    let Dset := (Icc 1 g).filter (fun i => L i ≤ Z)
    have hsplit : (∑ i ∈ Icc 1 g, J_def i) ≤ ∑ i ∈ Dset, 1288 * (L i) ^ (1 / 20 : ℝ) := by
      calc
        (∑ i ∈ Icc 1 g, J_def i)
          = (∑ i ∈ Dset, J_def i) + ∑ i ∈ (Icc 1 g).filter (fun i => ¬ L i ≤ Z), J_def i :=
            (sum_filter_add_sum_filter_not (Icc 1 g) (fun i => L i ≤ Z) J_def).symm
        _ ≤ (∑ i ∈ Dset, 1288 * (L i) ^ (1 / 20 : ℝ)) + 0 := by
            apply add_le_add
            · apply sum_le_sum; intro i hi
              exact hdef_bound i (mem_filter.1 hi).1 (mem_filter.1 hi).2
            · apply sum_nonpos; intro i hi
              exact hdef_zero i (mem_filter.1 hi).1 (lt_of_not_ge (mem_filter.1 hi).2)
        _ = ∑ i ∈ Dset, 1288 * (L i) ^ (1 / 20 : ℝ) := add_zero _
    refine hsplit.trans ?_
    by_cases hne : Dset.Nonempty
    · let i0 := Dset.min' hne
      have hi0_mem : i0 ∈ Dset := min'_mem Dset hne
      have hi0_icc : i0 ∈ Icc 1 g := (mem_filter.1 hi0_mem).1
      have hi0_ge1 : 1 ≤ i0 := (mem_Icc.1 hi0_icc).1
      have hi0_leZ : L i0 ≤ Z := (mem_filter.1 hi0_mem).2
      have hDsub : Dset ⊆ Icc i0 g := by
        intro i hi
        exact mem_Icc.2 ⟨min'_le Dset i hi, (mem_Icc.1 (mem_filter.1 hi).1).2⟩
      have hnonneg_t : ∀ i ∈ Icc i0 g, 0 ≤ 1288 * (L i) ^ (1 / 20 : ℝ) := by
        intro i hi
        have hLi : 0 ≤ L i := by linarith [hbase i (mem_Icc.2 ⟨hi0_ge1.trans (mem_Icc.1 hi).1, (mem_Icc.1 hi).2⟩)]
        positivity
      have hle_icc : (∑ i ∈ Dset, 1288 * (L i) ^ (1 / 20 : ℝ)) ≤
          1288 * ∑ i ∈ Icc i0 g, (L i) ^ (1 / 20 : ℝ) := by
        rw [mul_sum]
        exact sum_le_sum_of_subset_of_nonneg hDsub (fun i hi _ => hnonneg_t i hi)
      refine hle_icc.trans ?_
      let L' : ℕ → ℝ := fun k => if i0 + k ≤ g then L (i0 + k) else 0
      have hL'_eq : (∑ i ∈ Icc i0 g, (L i) ^ (1 / 20 : ℝ)) =
          ∑ k ∈ range (g + 1 - i0), (L' k) ^ (1 / 20 : ℝ) := by
        refine sum_bij (fun i _ => i - i0) ?_ ?_ ?_ ?_
        · intro i hi; obtain ⟨h1, h2⟩ := mem_Icc.1 hi; exact mem_range.2 (by omega)
        · intro i₁ hi₁ i₂ hi₂ heq; obtain ⟨h11, _⟩ := mem_Icc.1 hi₁; obtain ⟨h12, _⟩ := mem_Icc.1 hi₂; omega
        · intro k hk; have hlt := mem_range.1 hk
          exact ⟨i0 + k, mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
        · intro i hi
          obtain ⟨h1, h2⟩ := mem_Icc.1 hi
          simp only [L', Nat.add_sub_of_le h1, h2, ↓reduceIte]
      rw [hL'_eq]
      have hL'_nonneg : ∀ k, 0 ≤ L' k := by
        intro k; dsimp [L']; split_ifs with h
        · linarith [hbase (i0 + k) (mem_Icc.2 ⟨by omega, h⟩)]
        · exact le_rfl
      have hL'_step : ∀ k, L' (k + 1) ≤ (2 / 3 : ℝ) * L' k := by
        intro k; dsimp [L']
        by_cases h1 : i0 + (k + 1) ≤ g <;> by_cases h2 : i0 + k ≤ g <;> simp only [h1, h2, ↓reduceIte]
        · have hst := hstep (i0 + k) (by omega) (by omega)
          rw [show i0 + k + 1 = i0 + (k + 1) by omega] at hst
          linarith
        · omega
        · linarith [hbase (i0 + k) (mem_Icc.2 ⟨by omega, h2⟩)]
        · linarith
      have hdc := deficient_scale_charge L' (g + 1 - i0) (1 / 20 : ℝ) (by norm_num) hL'_nonneg hL'_step
      have hL'0 : (L' 0) ^ (1 / 20 : ℝ) ≤ Z ^ (1 / 20 : ℝ) := by
        have hle : i0 ≤ g := (mem_Icc.1 hi0_icc).2
        simp only [L', add_zero, hle, ↓reduceIte]
        exact Real.rpow_le_rpow (by linarith [hbase i0 hi0_icc]) hi0_leZ (by norm_num)
      have hden_pos : 0 < 1 - (2 / 3 : ℝ) ^ (1 / 20 : ℝ) :=
        sub_pos.2 (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num))
      calc
        1288 * ∑ k ∈ range (g + 1 - i0), (L' k) ^ (1 / 20 : ℝ)
          ≤ 1288 * ((L' 0) ^ (1 / 20 : ℝ) / (1 - (2 / 3 : ℝ) ^ (1 / 20 : ℝ))) :=
            mul_le_mul_of_nonneg_left hdc (by norm_num)
        _ ≤ 1288 * (Z ^ (1 / 20 : ℝ) / (1 - (2 / 3 : ℝ) ^ (1 / 20 : ℝ))) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL'0 hden_pos.le) (by norm_num)
        _ = 1288 / (1 - (2 / 3 : ℝ) ^ (1 / 20 : ℝ)) * Z ^ (1 / 20 : ℝ) := by ring
    · rw [not_nonempty_iff_eq_empty.1 hne, sum_empty]
      have hden_pos : 0 < 1 - (2 / 3 : ℝ) ^ (1 / 20 : ℝ) :=
        sub_pos.2 (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num))
      positivity
  -- Combine good and deficient sums
  let C1 : ℝ := 644 / (1 - (2 / 3 : ℝ) ^ (1 / 30 : ℝ)) + 288 * Cs
  let C2 : ℝ := 1288 / (1 - (2 / 3 : ℝ) ^ (1 / 20 : ℝ))
  have hC1 : 0 ≤ C1 := by
    have : 0 < 1 - (2 / 3 : ℝ) ^ (1 / 30 : ℝ) :=
      sub_pos.2 (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num))
    positivity
  have hC2 : 0 ≤ C2 := by
    have : 0 < 1 - (2 / 3 : ℝ) ^ (1 / 20 : ℝ) :=
      sub_pos.2 (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num))
    positivity
  change (∑ i ∈ Icc 1 g, (J_good i + J_def i)) ≤ max C1 C2 * (1 + Z ^ (1 / 20 : ℝ))
  rw [sum_add_distrib]
  have hgood_tot : (∑ i ∈ Icc 1 g, J_good i) ≤ C1 := by
    calc
      (∑ i ∈ Icc 1 g, J_good i)
        ≤ ∑ i ∈ Icc 1 g, (644 * (L i) ^ (-1 / 30 : ℝ) +
            16 * ((Real.log (L i) / Real.log 2) ^ 5 + 1) *
              (2 : ℝ) ^ (-((Real.log (L i) / Real.log 2) ^ (2 / 5 : ℝ) / 64))) :=
          sum_le_sum hgood_bound
      _ = 644 * (∑ i ∈ Icc 1 g, (L i) ^ (-1 / 30 : ℝ)) +
            16 * (∑ i ∈ Icc 1 g, ((Real.log (L i) / Real.log 2) ^ 5 + 1) *
              (2 : ℝ) ^ (-((Real.log (L i) / Real.log 2) ^ (2 / 5 : ℝ) / 64))) := by
          rw [sum_add_distrib, mul_sum, mul_sum]
          congr 1; apply sum_congr rfl; intro i _; ring
      _ ≤ 644 * (1 / (1 - (2 / 3 : ℝ) ^ (1 / 30 : ℝ))) + 16 * (18 * Cs) :=
          add_le_add (mul_le_mul_of_nonneg_left hgeom_good (by norm_num))
            (mul_le_mul_of_nonneg_left hstr_sum (by norm_num))
      _ = C1 := by dsimp [C1]; ring
  calc
    (∑ i ∈ Icc 1 g, J_good i) + ∑ i ∈ Icc 1 g, J_def i
      ≤ C1 + C2 * Z ^ (1 / 20 : ℝ) := add_le_add hgood_tot hdef_sum
    _ ≤ max C1 C2 * 1 + max C1 C2 * Z ^ (1 / 20 : ℝ) := by
        apply add_le_add
        · linarith [le_max_left C1 C2]
        · exact mul_le_mul_of_nonneg_right (le_max_right C1 C2) (Real.rpow_nonneg (by linarith [hZ]) _)
    _ = max C1 C2 * (1 + Z ^ (1 / 20 : ℝ)) := by ring

theorem total_sampling_charge_bound (K Z : ℝ) (g : ℕ) (L : ℕ → ℝ) (d : ℕ → ℕ)
    (J_good J_def : ℕ → ℝ)
    (hK : 1 ≤ K) (hZ : 1 ≤ Z)
    (hbase : ∀ i ∈ Icc 1 g, 2 ≤ L i)
    (hstep : ∀ i, 1 ≤ i → i < g → (3 / 2 : ℝ) * L (i + 1) ≤ L i)
    (hgood_bound : ∀ i ∈ Icc 1 g,
      J_good i ≤ 644 * (L i) ^ (-1 / 30 : ℝ) +
        16 * ((Real.log (L i) / Real.log 2) ^ 5 + 1) *
          (2 : ℝ) ^ (-((Real.log (L i) / Real.log 2) ^ (2 / 5 : ℝ) / 64)))
    (hdef_zero : ∀ i ∈ Icc 1 g, Z < L i → J_def i ≤ 0)
    (hdef_bound : ∀ i ∈ Icc 1 g, L i ≤ Z → J_def i ≤ 1288 * (L i) ^ (1 / 20 : ℝ)) :
    ∃ C_J : ℝ, 0 ≤ C_J ∧
      (∑ i ∈ Icc 1 g, (J_good i + J_def i)) ≤ C_J * (1 + Z ^ (1 / 20 : ℝ)) :=
  ⟨absCJ, absCJ_nonneg, total_sampling_charge_bound_abs K Z g L d J_good J_def
    hK hZ hbase hstep hgood_bound hdef_zero hdef_bound⟩

end
end MultiplicationBudget.RollingFourier
