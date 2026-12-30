module

public import LogRank.WeightTollBase
public import LogRank.TraceCapRecovery

/-! Large total weight damps the omitted moment independently of the word length. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.WeightToll

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression Square Grade Rounds
variable {X Z : Type} {j d D k G B n m a : ℕ} {w : Z → ℕ} {c ε S γ β : ℝ}
    {z : X → Z → ℝ}

theorem large (hb : 2 ≤ B) (hG : 1 ≤ G) (hn : 32768*G < n) :
    (B:ℝ)^8192 ≤ toll B (4*G) n := by
  rw [toll,← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (b_one hb)
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (show 8192*(4*G) ≤ n by omega)

theorem enough (hb : 2 ≤ B) (ha : a ≤ 434) (hd : d+d+1 ≤ B) :
    ((d+d:ℕ):ℝ)+1 ≤ (1/(B:ℝ)^(16*a-4))^2*((B:ℝ)^8192)^2 := by
  have hp := b_pos hb
  apply le_trans (by exact_mod_cast hd : ((d+d:ℕ):ℝ)+1 ≤ B)
  rw [div_pow,one_pow,one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity),
    ← pow_mul,← pow_succ',← pow_mul]
  exact pow_le_pow_right₀ (b_one hb) (by omega)

theorem scaled (hb : 2 ≤ B) (hG : 1 ≤ G) (hc : 1 ≤ c)
    (hc₁ : (D:ℝ)+1 ≤ ε^2*(c^(j+1))^2)
    (hc₂ : (D:ℝ)+1 ≤ ε^2*((B:ℝ)^8192)^2) :
    TraceCap.Scaled (grow B G w c) w (32768*G) j D ε := by
  refine ⟨fun i => one_le_mul_of_one_le_of_one_le hc (one hb _ _),?_⟩
  intro v hv
  rw [eval_grow hb]
  have hp := zero_lt_one.trans_le hc
  rcases hv with h|h
  · exact hc₁.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ((pow_le_pow_right₀ hc h).trans
        (le_mul_of_one_le_right (by positivity) (one hb _ _))) 2) (sq_nonneg _))
  have hm := large hb hG h
  exact hc₂.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (hm.trans (le_mul_of_one_le_left ((by positivity : (0:ℝ) ≤ (B:ℝ)^8192).trans hm)
      (one_le_pow₀ hc))) _) (sq_nonneg _))

end LogRank.WeightToll
