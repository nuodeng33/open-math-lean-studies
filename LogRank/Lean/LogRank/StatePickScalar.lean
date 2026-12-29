module

public import LogRank.SignBlocks
public import LogRank.SignalLaw

/-! The conditional cost is controlled by differences of positive square roots, including at zero. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.StatePick

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth
variable {t c e : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

def slope (e b : ℝ) := if b = 0 then log e else 1 + log b

theorem scale_log {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a-b ≤ a * log a - a * log b := by
  rcases ha.eq_or_lt with hz|hp
  · rw [← hz]
    linarith
  have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hb hp)) ha
  rw [Real.log_div hb.ne' hp.ne',mul_sub,mul_sub,mul_div_cancel₀ _ hp.ne'] at hh
  linarith only [hh]

theorem root_log {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 < e) :
    a+b-2*(√a*√b) ≤ a*log a - a*slope e b + b + e := by
  by_cases hz : b = 0
  · simpa [hz,slope,sub_eq_add_neg,add_comm,add_assoc,add_left_comm] using
      (show a ≤ a*log a-a*log e+e by linarith only [scale_log ha he])
  rw [slope,ite_eq_right hz]
  rcases ha.eq_or_lt with h|hp
  · rw [← h]; simp; linarith
  have hp' := Real.sqrt_pos.mpr hp
  have hq' := Real.sqrt_pos.mpr (lt_of_le_of_ne hb (Ne.symm hz))
  have hv := log_le_sub_one_of_pos (div_pos hq' hp')
  rw [log_div hq'.ne' hp'.ne',Real.log_sqrt hb,Real.log_sqrt ha] at hv
  have hu := mul_le_mul_of_nonneg_left hv ha
  have hs : a*(√b/√a) = √a*√b := by
    rw [← mul_div_assoc,div_eq_iff hp'.ne']
    rw [mul_right_comm _ (√b),← sq,Real.sq_sqrt ha]
  rw [mul_sub,mul_sub,hs] at hu
  linarith only [hu,he]

end LogRank.StatePick
