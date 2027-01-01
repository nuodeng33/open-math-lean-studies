module

public import LogRank.RillRunPlan
public import LogRank.WeightTollShift
public import LogRank.WeightTollScale

/-! Pay the varying grade cutoff out of the same coordinate weights. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RillRun

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b d e j k l m n p q r s t u v B C G K L : ℕ}
    {f : X → Y → Bool} {c : ℝ}

open WeightToll

theorem slot_large (hn : 8 ≤ n) : 32768 ≤ slot n := by
  exact Nat.le_mul_of_pos_right _ (by positivity : 0 < n^2)

theorem grades_large (hn : 8 ≤ n) : 65536 ≤ grades n := by
  have := slot_large hn
  unfold grades
  omega

theorem grade_tail (hb : 2 ≤ B) (hG : 1 ≤ G) (hv : slot n*G < t) :
    (B:ℝ)^(8192*n^2) ≤ toll B (4*G) t := by
  rw [toll,← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (b_one hb)
  rw [le_div_iff₀ (by positivity)]
  have ht : (8192*n^2)*(4*G) ≤ t := by
    rw [show 8192*n^2*(4*G) = slot n*G by unfold slot; ring]
    exact hv.le
  exact_mod_cast ht

theorem grade_enough (hn : 8 ≤ n) (hb : 2 ≤ B) (ha : a ≤ n^2) (hd : d+d+1 ≤ B) :
    ((d+d:ℕ):ℝ)+1 ≤ (1/(B:ℝ)^(16*a-4))^2*((B:ℝ)^(8192*n^2))^2 := by
  have hp := b_pos hb
  have hi : 1 ≤ n^2 := one_le_pow₀ (by omega)
  apply le_trans (by exact_mod_cast hd : ((d+d:ℕ):ℝ)+1 ≤ B)
  rw [div_pow,one_pow,one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity),
    ← pow_mul,← pow_succ',← pow_mul]
  exact pow_le_pow_right₀ (b_one hb) (by omega)

theorem grade_scaled {w : Z → ℕ} {ε : ℝ}
    (hb : 2 ≤ B) (hG : 1 ≤ G) (hc : 1 ≤ c)
    (hc₁ : (d:ℝ)+1 ≤ ε^2*(c^(j+1))^2)
    (hc₂ : (d:ℝ)+1 ≤ ε^2*((B:ℝ)^(8192*n^2))^2) :
    TraceCap.Scaled (grow B G w c) w (slot n*G) j d ε := by
  refine ⟨fun i => one_le_mul_of_one_le_of_one_le hc (one hb _ _),?_⟩
  intro v hv
  rw [eval_grow hb]
  rcases hv with h|h
  · exact hc₁.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ((pow_le_pow_right₀ hc h).trans
        (le_mul_of_one_le_right (by positivity) (one hb _ _))) 2) (sq_nonneg _))
  have hm := grade_tail hb hG h
  exact hc₂.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (hm.trans (le_mul_of_one_le_left ((by positivity : (0:ℝ) ≤ (B:ℝ)^(8192*n^2)).trans hm)
      (one_le_pow₀ hc))) _) (sq_nonneg _))

theorem grade_shift [Fintype Z] (hn : 8 ≤ n) (hb : 2 ≤ B) (hG : 1 ≤ G) (w : Z → ℕ)
    (z : Z → ℝ) (c : ℝ) :
    en (bill B (grades n*G) w (grow B G w c * z)) ≤ c^2*en (bill B (2*G) w z) := by
  apply le_trans _ (WeightToll.shift hb hG w z c)
  rw [en_sum,en_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [WeightToll.bill,mul_pow (toll _ _ _)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply pow_le_pow_left₀ (zero_le_one.trans (one hb _ _))
  apply Real.rpow_le_rpow_of_exponent_le (b_one hb)
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact_mod_cast (Nat.mul_le_mul_right G (grades_large hn))

end LogRank.RillRun
