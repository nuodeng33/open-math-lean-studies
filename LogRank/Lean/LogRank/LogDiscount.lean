module

public import LogRank.FiniteLayers

/-! A rectangular estimate with a free logarithmic offset.
Multiplying by a positive test costs the logarithm of its cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive Correlation SparsePhase

variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool} {b : Bool}
    {W Z z : X → Y → ℝ} {c L d e : ℝ} {K p : ℕ}

def Discount (W Z : X → Y → ℝ) (c : ℝ) : Prop :=
  ∀ (d : ℝ), 1 ≤ d → ∀ S T,
    box (fun x y => W x y - Real.log d*Z x y) S T ≤ c/d

def gain (f : X → Y → Bool) (b : Bool) (e : ℝ) (a : ℕ) (x : X) (y : Y) :=
  (a:ℝ)/2 * (1-error f b x y/e)

theorem log_price {u w : ℝ} {a : ℕ} (hu : 0 ≤ u) (hw : 0 < w)
    (hc : w ≤ (max (1/2) u)^a) (hd : 1 ≤ d) :
    w*((a:ℝ)/2 * (1-u)-Real.log d) ≤ 1/d := by
  have hp : 0 < d := by linarith
  rcases le_total 1 u with hhigh|hsmall
  · exact (mul_nonpos_of_nonneg_of_nonpos hw.le (sub_nonpos.mpr
      ((mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans
        (Real.log_nonneg hd)))).trans (by positivity)
  have ht : 0 < max (1/2) u := lt_max_of_lt_left (by norm_num)
  have hm := Real.log_le_log hw hc
  rw [Real.log_pow] at hm
  have he : (1-u)/2 ≤ -Real.log (max (1/2) u) := by
    have hl := Real.log_le_sub_one_of_pos ht
    rcases le_total (1/2) u with h|h
    · rw [max_eq_right h] at *
      linarith
    rw [max_eq_left h] at *
    linarith
  have ha : (a:ℝ)/2 * (1-u) - Real.log d ≤ Real.log (1/(w*d)) := by
    rw [Real.log_div one_ne_zero (by positivity),Real.log_one,Real.log_mul hw.ne' hp.ne']
    linarith only [hm,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) a)]
  apply (mul_le_mul_of_nonneg_left (ha.trans
    ((Real.log_le_sub_one_of_pos (by positivity)).trans (sub_le_self _ zero_le_one))) hw.le).trans_eq
  field_simp

theorem discounted [Nonempty X] [Nonempty Y] (h : Calibrated f b K p e) :
    Discount (gain f b e (Correlation.exponent K p)) (fun _ _ => 1) (area X Y) := by
  intro d hd S T
  have hp : 0 < d := by linarith
  have hn := area_pos X Y
  by_cases hs : S.Nonempty
  case neg => simp [box,not_nonempty_iff_eq_empty.mp hs]; positivity
  by_cases ht : T.Nonempty
  case neg => simp [box,not_nonempty_iff_eq_empty.mp ht]; positivity
  have he := h.pos
  have hz := vol_pos hs ht
  have hw := div_pos hz hn
  have hx := log_price (u := rate f b S T/e) (by unfold rate; positivity) hw
    ((div_le_iff₀ hn).mpr (by rw [mul_comm]; exact h.control S T hs ht)) hd
  have hh := mul_le_mul_of_nonneg_left hx hn.le
  rw [← mul_assoc,mul_div_cancel₀ _ hn.ne',mul_one_div] at hh
  apply le_trans _ hh
  apply le_of_eq
  simp only [box,gain,mul_one,sum_sub_distrib,← mul_sum,← sum_div,count,
    sum_const,nsmul_eq_mul,rate,vol]
  unfold vol at hz
  field_simp

omit [Fintype X] [Fintype Y] in
theorem Discount.multiply (h : Discount W Z c) (hc : 0 ≤ c) (hL : 1 ≤ L)
    (hz : LogRank.Positive.Cost z L) :
    Discount (fun x y => z x y * (W x y-Real.log L*Z x y)) (z*Z) c := by
  intro d hd S T
  have hp : 0 < d := by linarith
  have hq : 0 < L := by linarith
  apply le_trans _ ((hz _ _ (by positivity) (h (L*d) (one_le_mul_of_one_le_of_one_le hL hd))
    S T).trans_eq (show L * (c/(L*d)) = c/d by field_simp))
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [Real.log_mul hq.ne' hp.ne']
  simp only [Pi.mul_apply]
  ring

end LogRank.Signal
