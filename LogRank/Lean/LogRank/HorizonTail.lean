module

public import LogRank.HorizonBase

/-! A positive read of order n discards every word shorter than n. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Horizon

open Finset Matrix Jet Square Compression
open scoped Classical

variable {Z : Type} [Fintype Z] {d k n : ℕ} {L ε : ℝ}

private theorem shorten_damp (h : 2*k ≤ d) (L : ℝ) (f : Key Z d → ℝ) :
    truncate h (lowBand k (damp Z d L *ᵥ f)) =
      dilate L⁻¹ (truncate h (lowBand k f)) := by
  funext a
  have hx : (embed Z h a).val.length = a.val.length := rfl
  simp only [truncate,lowBand,Pi.sub_apply,above,damp_apply,dilate,hx,inv_pow]
  split <;> simp

private theorem read_tail (hn : 1 ≤ n) (hn' : n ≤ 2*k)
    (hl : 2*(k:ℝ) ≤ L) (he : ¬ Need k L ε n)
    (H : Op Z d) (hh : Moment.Contractive H) (hz : ∀ i, H (empty _ _) i = 0)
    (p : Key Z d → ℝ) :
    en (Square.read H (dilate L⁻¹ p) n) ≤ en p * ε := by
  have hnk : (n:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast hn'
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hL : 0 < L := hn0.trans_le (hnk.trans hl)
  have hr : (n:ℝ)/L ≤ 1 := div_le_one_of_le₀ (hnk.trans hl) hL.le
  have hε : (2*(k:ℝ)/L)^(2*n) ≤ ε := le_of_not_gt he
  let q := dilate L⁻¹ p
  have hzero : Square.read H (lowBand (n-1) q) n = 0 :=
    read_degree H hz _ fun a ha => lowBand_degree _ _ a (by omega)
  have hread := deep_read_error hh (lowBand (n-1) q) q n
  rw [hzero,sub_zero,lowBand,sub_sub_cancel] at hread
  apply hread.trans
  rw [mul_comm (en p),en_sum,en_sum,mul_sum]
  refine sum_le_sum fun a _ => ?_
  by_cases ha : n-1 < a.val.length
  · have hpow : ((n:ℝ)/L)^(a.val.length*2) ≤ ε :=
      (pow_le_pow_of_le_one (by positivity) hr (show 2*n ≤ a.val.length*2 by omega)).trans
        ((pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hnk hL.le) _).trans hε)
    rw [dilate,above,ite_eq_left ha]
    unfold q
    rw [dilate,← mul_assoc,← mul_pow,← div_eq_mul_inv,mul_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  have he0 : 0 ≤ ε := (by positivity : 0 ≤ (2*(k:ℝ)/L)^(2*n)).trans hε
  simp only [dilate,above,ha,ite_false,mul_zero,zero_pow (by decide : 2 ≠ 0)]
  positivity

theorem automatic_read {f : Key Z d → ℝ} (h : 2*k ≤ d) (hf : en f ≤ 1)
    (hl : 2*(k:ℝ) ≤ L) (hn : 1 ≤ n) (hn' : n ≤ 2*k) (he : ¬ Need k L ε n)
    (H : Op Z (2*k)) (hh : Moment.Contractive H) (hz : ∀ i, H (empty _ _) i = 0) :
    let g := truncate h (lowBand k (damp Z d L *ᵥ f))
    en (Square.read H (concat g g) n) ≤ (((2*k:ℕ):ℝ)+1)*ε := by
  let u := truncate h (lowBand k f)
  have hu : en u ≤ 1 := (truncate_en _ h).trans ((lowBand_cost _ _).trans hf)
  have hq : en (concat u u) ≤ ((2*k:ℕ):ℝ)+1 :=
    (concat_cost u u).trans (mul_le_of_le_one_right (by positivity)
      ((mul_le_of_le_one_right (en_nn _) hu).trans hu))
  have hε : (2*(k:ℝ)/L)^(2*n) ≤ ε := le_of_not_gt he
  have he0 : 0 ≤ ε := (pow_nonneg (div_nonneg (by positivity)
    ((by positivity : 0 ≤ 2*(k:ℝ)).trans hl)) _).trans hε
  dsimp only
  rw [shorten_damp,← grade_concat]
  exact (read_tail hn hn' hl he H hh hz (concat u u)).trans
    (mul_le_mul_of_nonneg_right hq he0)

end LogRank.Horizon
