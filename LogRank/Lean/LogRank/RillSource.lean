module

public import LogRank.RillScaled
public import LogRank.BrookSource

/-! The source error has two extra powers of the discount gap. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook.Rill

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate

set_option exponentiation.threshold 6500

variable {L : ℝ} {m : ℕ}

theorem source_price (hm : 1 ≤ m) (hc : 2^400*((m:ℝ)+1)^6 ≤ L) :
    2^29/L^2 ≤ (1/(m:ℝ))^4 / 2^260 := by
  have hmp : 0 < (m:ℝ) := by positivity
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hc
  have hw : 2^145*(m:ℝ)^2 ≤ L := by
    apply le_trans _ hc
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by decide))
      ((pow_le_pow_left₀ hmp.le (le_add_of_nonneg_right zero_le_one) 2).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_left hmp.le) (by decide))) (by positivity) (by positivity)
  rw [_root_.one_div_pow,div_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hw 2)
  rw [mul_pow,← pow_mul,← pow_mul,← mul_assoc,mul_right_comm ((2:ℝ)^29),← pow_add]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (by decide)) (by positivity)

variable {Z : Type} [Fintype Z] {D d N k : ℕ} {u : Coef Z D} {t : ℝ}
    {p : FieldOf (Key Z D)}

theorem source_le (hm : 1 ≤ m) (hc : 2^400*((m:ℝ)+1)^6 ≤ L) (hu : central u) (hk : 1 ≤ k) (hd : k+k=d)
    (hp : Within k p) (hL : 2^160 ≤ L) (_ht : 0 ≤ t) (hT : t ≤ bandTime (N+1)) :
    vsq d (source (changeProduct (Q u)) d (√(d:ℝ)*L)
       (fun i => W (bandTime (N+1)) (band u N i) t)
       (fun i => V (band u N i) t)
       (fun i => b (band u N i) t) p) ≤
      (1/(m:ℝ))^4 * (load d (fun i => g (band u N i) t) (p*p) + sqMean d (p*p)) / 2^260 := by
  refine (source_cost hu (by omega : 1 ≤ d) hd.le hp
    (le_trans (by norm_num) hL) hT).trans ?_
  refine (mul_le_mul_of_nonneg_right (source_price hm hc)
    (SourceProof.load_nn (fun _ => (g_pos _ _).le) _ _)).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sqMean_nn _)) (by positivity))
    (by positivity)

end LogRank.Square.Fast.Brook.Rill
