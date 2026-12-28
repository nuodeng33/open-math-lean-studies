module

public import LogRank.SquareDeepRead

/-! Energy control of low degrees and tails after the actual inverse-length scaling. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression
open scoped Classical

variable {Z : Type} {d k : ℕ} {L r ε : ℝ}

def lowBand (k : ℕ) (f : Key Z d → ℝ) := f - above k f

theorem lowBand_plus (k : ℕ) (f : Key Z d → ℝ) :
    lowBand k f + above k f = f := sub_add_cancel _ _

theorem lowBand_degree (k : ℕ) (f : Key Z d → ℝ) :
    DegreeLE (lowBand k f) k := by
  intro a ha
  simp [lowBand,above,ha]

theorem lowBand_empty (k : ℕ) (f : Key Z d → ℝ) :
    lowBand k f (empty Z d) = f (empty Z d) := by
  simp [lowBand,above,empty]

variable [Fintype Z]

theorem lowBand_square (k : ℕ) (f : Key Z d → ℝ) :
    DegreeLE (concat (lowBand k f) (lowBand k f)) (2*k) := by
  rw [two_mul]
  exact (lowBand_degree k f).concat (lowBand_degree k f)

variable {f : Key Z d → ℝ}

theorem lowBand_cost (k : ℕ) (f : Key Z d → ℝ) : en (lowBand k f) ≤ en f := by
  rw [en_sum,en_sum]
  refine sum_le_sum fun a _ => ?_
  by_cases h : k < a.val.length
  · simp [lowBand,above,h,sq_nonneg]
  simp [lowBand,above,h]

theorem lowBand_grade (k : ℕ) (f : Key Z d → ℝ) (r : ℝ) :
    en (dilate r (lowBand k f)) ≤ en (dilate r f) := by
  have he : dilate r (lowBand k f) = lowBand k (dilate r f) := by
    funext a
    simp only [lowBand,dilate,Pi.sub_apply,above]
    split <;> simp
  rw [he]
  exact lowBand_cost _ _

theorem damp_grade_apply (r L : ℝ) (f : Key Z d → ℝ) (a : Key Z d) :
    dilate r (damp Z d L *ᵥ f) a = (r/L)^a.val.length * f a := by
  rw [dilate,damp_apply,div_pow,div_eq_mul_inv,mul_assoc]

theorem damp_grade (hf : en f ≤ 1) (hr : 0 ≤ r) (hl : r ≤ L) (hL : 0 < L) :
    en (dilate r (damp Z d L *ᵥ f)) ≤ 1 := by
  apply le_trans _ hf
  rw [en_sum,en_sum]
  refine sum_le_sum fun a _ => ?_
  rw [damp_grade_apply,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by positivity)
    (pow_le_one₀ (by positivity) ((div_le_iff₀ hL).mpr (by simpa using hl))))

theorem damp_tail (hf : en f ≤ 1) (hr : 0 ≤ r) (hk : r ≤ 2*(k:ℝ)) (hl : 2*(k:ℝ) ≤ L)
    (hL : 0 < L) (ht : (2*(k:ℝ)/L)^k ≤ ε) :
    en (dilate r (above k (damp Z d L *ᵥ f))) ≤ ε^2 := by
  apply le_trans _ (mul_le_of_le_one_right (sq_nonneg ε) hf)
  rw [en_sum,en_sum,mul_sum]
  refine sum_le_sum fun a _ => ?_
  by_cases ha : k < a.val.length
  · have he : (r/L)^a.val.length ≤ ε := by
      have hh : r/L ≤ 1 := (div_le_iff₀ hL).mpr (by simpa using hk.trans hl)
      apply (pow_le_pow_of_le_one (by positivity) hh ha.le).trans
      exact (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hk hL.le) _).trans ht
    have hx : dilate r (above k (damp Z d L *ᵥ f)) a =
        dilate r (damp Z d L *ᵥ f) a := by simp [dilate,above,ha]
    rw [hx,damp_grade_apply,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 2) (sq_nonneg _)
  simp only [dilate,above,ha,ite_false,mul_zero,zero_pow (by decide : 2 ≠ 0)]
  positivity

theorem damp_tail_one (hf : en f ≤ 1) (hk : 1 ≤ k) (hl : 2*(k:ℝ) ≤ L)
    (ht : (2*(k:ℝ)/L)^k ≤ ε) :
    en (above k (damp Z d L *ᵥ f)) ≤ ε^2 := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hh (u : Key Z d → ℝ) : dilate 1 u = u := by funext a; simp [dilate]
  have hu := damp_tail hf zero_le_one (by linarith) hl (by linarith) ht
  rwa [hh] at hu

end LogRank.Square
