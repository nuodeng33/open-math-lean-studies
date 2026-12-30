module

public import LogRank.BrookRatesProbe
public import LogRank.ArcReadGain

/-! The terminal band needs no resolvent bound. Its letter is damped already. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real Matrix Jet Compression
open scoped Classical
variable {Z : Type} [Fintype Z] {d N s : ℕ} {f u : Coef Z d} {t η L : ℝ} {H : Op Z d}

theorem dial_gap (u : Coef Z d) (ht : t ≤ bandTime (N+1)) (he : 0 < η)
    (hn : 1 ≤ (16:ℝ)^(N+1)*η) :
    Cost (bandDial u N t - earlyDial u N t) ((2*exp t*η)^2) := by
  rw [bandDial,earlyDial,diagonal_sub]
  apply rate_diagonal
  intro i
  by_cases hi : band u N i ≤ N
  · rw [ite_eq_left hi,sub_self,abs_zero]
    positivity
  have h := band_bound u N i
  rw [ite_eq_right hi,sub_zero,abs_of_pos (W_pos _ _ _),show band u N i = N+1 by omega]
  apply (le_mul_of_one_le_right (W_pos _ _ _).le hn).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (W_pace ht (band_le_exp le_rfl)) he.le

theorem rate_raw (hl : 1 ≤ L) (hs : s ≤ d) (hh : Moment.Contractive H)
    (hz : ∀ i, H (empty Z d) i = 0) (hf : en (dilate (d*L) f) ≤ 1) :
    L^(2*s) * en (read H (concat f f) s) ≤ (d:ℝ)+1 := by
  have hL := zero_le_one.trans hl
  have hu : en (dilate s (dilate L f)) ≤ 1 := by
    apply le_trans _ hf
    rw [en_sum,en_sum]
    refine sum_le_sum fun a _ => ?_
    rw [dilate,dilate,dilate,← mul_assoc,← mul_pow,mul_pow _ (f a),mul_pow _ (f a)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply pow_le_pow_left₀ (by positivity) _ 2
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hL) _
  rw [Nat.mul_comm 2 s,pow_mul,← en_factor,← DoubleMark.boost_dilate hl]
  apply (read_grade (DoubleMark.boost_short hl hh hz) _ _).trans
  rw [grade_concat,grade_concat]
  exact (concat_cost _ _).trans (mul_le_of_le_one_right (by positivity)
    ((mul_le_of_le_one_right (en_nn _) hu).trans hu))

theorem rate_tail (u : Coef Z d) (ht : t ≤ bandTime (N+1)) (he : 0 < η)
    (hn : 1 ≤ (16:ℝ)^(N+1)*η) (hl : 1 ≤ L) (hs : s ≤ d)
    (hf : en (dilate (d*L) f) ≤ 1) :
    L^(2*s) * en (read (letter (Q u) * bandDial u N t) (concat f f) s -
      read (letter (Q u) * earlyDial u N t) (concat f f) s) ≤
      4^s * ((2*exp t*η)^2) * ((d:ℝ)+1) := by
  have hc := (dial_gap u ht he hn).transp (sq_nonneg _)
  rw [transpose_sub] at hc
  rw [read_reshape,read_reshape,← sub_mulVec]
  have hd := factor_difference (bandDial_short u ht).trans (earlyDial_short u ht).trans
    (sq_nonneg _) hc s (read (letter (Q u)) (concat f f) s)
  apply (mul_le_mul_of_nonneg_left hd (pow_nonneg (zero_le_one.trans hl) _)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (rate_raw hl hs (letter_short (Q_right u)) (letter_zero _) hf) (by positivity)

end LogRank.Square.Fast.Brook
