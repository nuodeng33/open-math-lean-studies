module

public import LogRank.TurnsCore
public import LogRank.AllPowers

/-! Uniform integer budgets for a fixed number of alternating messages. -/

@[expose] public section
set_option autoImplicit false
namespace LogRank.Turns

open Real LogRankConjecture

private theorem height_rpow_le (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (height r : ℝ) ≤ (ε⁻¹ / log 2 + 1) * ((r : ℝ) + 1) ^ ε := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hp : 1 ≤ ((r : ℝ) + 1) ^ ε :=
    one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg _)) hε.le
  have hr := Real.rpow_le_rpow (Nat.cast_nonneg r) (le_add_of_nonneg_right zero_le_one) hε.le
  calc
    _ ≤ logb 2 r + 1 := (log_height r).2
    _ ≤ ((r : ℝ) + 1) ^ ε / ε / log 2 + ((r : ℝ) + 1) ^ ε :=
      add_le_add (div_le_div_of_nonneg_right
        ((Real.log_le_rpow_div (Nat.cast_nonneg r) hε).trans
          (div_le_div_of_nonneg_right hr hε.le)) hl.le) hp
    _ = _ := by ring

/-- One integer budget bounds the height and all communication costs at the given rank. -/
private theorem rate_budget {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℕ, ∃ d : ℕ,
      (∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
        (commMatrix f).rank ≤ r → detCommComplexity f ≤ d) ∧
      height r ≤ d ∧ (d : ℝ) + 1 ≤ K * ((r : ℝ) + 1) ^ ε := by
  obtain ⟨C, hC, hc⟩ := Rounds.subpolynomial ε hε
  have hl : 0 < log 2 := log_pos (by norm_num)
  let M := C + (ε⁻¹ / log 2 + 1)
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M + 2, by positivity, ?_⟩
  intro r
  let p := ((r : ℝ) + 1) ^ ε
  have hp : 1 ≤ p := one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg _)) hε.le
  have hp' : 0 ≤ p := zero_le_one.trans hp
  refine ⟨⌈M * p⌉₊, ?_, ?_, ?_⟩
  · intro X Y _ _ f hr
    apply (Nat.cast_le (α := ℝ)).mp
    apply (hc X Y f).trans
    apply le_trans _ (Nat.le_ceil _)
    exact mul_le_mul (le_add_of_nonneg_right (by positivity))
      (Real.rpow_le_rpow (by positivity) (add_le_add_left (Nat.cast_le.mpr hr) _) hε.le)
      (by positivity) hM.le
  · apply (Nat.cast_le (α := ℝ)).mp
    exact (height_rpow_le r hε).trans
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) hp').trans (Nat.le_ceil _))
  · have hceil := Nat.ceil_lt_add_one (mul_nonneg hM.le hp')
    change (⌈M * p⌉₊ : ℝ) + 1 ≤ (M + 2) * p
    linarith only [hceil, hp]

private theorem rate_base (r k : ℕ) (hk : 0 < k) :
    ∃ b : ℕ, 2 ≤ b ∧ r ≤ b ^ k ∧ (b : ℝ) ≤ 4 * ((r : ℝ) + 1) ^ (k : ℝ)⁻¹ := by
  obtain ⟨b, hb, _, hr, hc⟩ := Rounds.cap_exists 2 k r hk
  refine ⟨b, hb, hr, le_of_pow_le_pow_left₀ hk.ne' (by positivity) ?_⟩
  rw [mul_pow, Real.rpow_inv_natCast_pow (by positivity) hk.ne']
  exact_mod_cast hc

/-- Fixed-message budgets with exponent the reciprocal of the message count,
plus any prescribed positive error. -/
theorem rates (k : ℕ) (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, ∃ d b : ℕ,
      (∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
        (commMatrix f).rank ≤ r → detCommComplexity f ≤ d) ∧
      height r ≤ d ∧ 2 ≤ b ∧ r ≤ b ^ k ∧ 0 < b ∧
      (2 : ℝ) ^ 110 * k * b * (d + 1) + 1 ≤ C * ((r : ℝ) + 1) ^ ((k : ℝ)⁻¹ + ε) := by
  obtain ⟨K, hK, h⟩ := rate_budget hε
  let A := (2 : ℝ) ^ 110 * k
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A * 4 * K + 1, by positivity, ?_⟩
  intro r
  obtain ⟨d, hc, hh, hd⟩ := h r
  obtain ⟨b, hb, hr, hb'⟩ := rate_base r k (by omega)
  refine ⟨d, b, hc, hh, hb, hr, by omega, ?_⟩
  have hp : 1 ≤ ((r : ℝ) + 1) ^ ((k : ℝ)⁻¹ + ε) :=
    one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by positivity)
  rw [add_mul (A * 4 * K), one_mul]
  apply add_le_add _ hp
  rw [Real.rpow_add (by positivity : 0 < (r : ℝ) + 1)]
  calc
    _ ≤ A * (4 * ((r : ℝ) + 1) ^ (k : ℝ)⁻¹) * (K * ((r : ℝ) + 1) ^ ε) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hb' hA) hd (by positivity) (by positivity)
    _ = _ := by ring

end LogRank.Turns

