module

public import LogRank.RetainSet

/-! Remove both tails of the log likelihood at the same time. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Nonempty X] [Nonempty Y] [Nonempty I] [Nonempty J]
    {p u : X → ℝ} {q v : Y → ℝ} {a w : I → ℝ} {c z : J → ℝ}
    {l : I → X} {r : J → Y} {f : X → Y → Bool} {b : Bool} {H L R : ℕ}

variable {m d : ℝ}

theorem tail_atom {w : ℝ} (h : 0 < w) (ht : m < |Real.log w|) :
    Real.exp m * w ≤ 1 + w^2 := by
  rcases lt_abs.mp ht with hu|hu
  · have he := (Real.exp_lt_exp.mpr hu).le
    rw [Real.exp_log h] at he
    nlinarith only [mul_le_mul_of_nonneg_right he h.le]
  have he := (Real.exp_lt_exp.mpr hu).le
  rw [Real.exp_neg,Real.exp_log h] at he
  exact (mul_le_mul_of_nonneg_right he h.le).trans ((inv_mul_cancel₀ h.ne').le.trans
    (le_add_of_nonneg_right (sq_nonneg _)))

theorem log_core (p : X → ℝ) (hp : Law p) (h : ∀ x, 0 < p x)
    (hs : avg (fun i => p i^2) ≤ Real.exp (5/2)) (m : ℝ) :
    ∃ S : Finset X, (∀ i ∈ S, |Real.log (p i)| ≤ m) ∧
      Real.exp m*(1-weight p S) ≤ 1 + Real.exp (5/2) := by
  classical
  let S := univ.filter fun x => |Real.log (p x)| ≤ m
  refine ⟨S,fun i hi => (mem_filter.mp hi).2,?_⟩
  have hx i : Real.exp m*(p i-(if |Real.log (p i)| ≤ m then p i else 0)) ≤ 1+p i^2 := by
    split
    · rw [sub_self,mul_zero]; positivity
    next hn => rw [sub_zero]; exact tail_atom (h i) (lt_of_not_ge hn)
  have hh := sum_le_sum (s := univ) fun i _ => hx i
  rw [← mul_sum,sum_sub_distrib,hp.total,← sum_filter,sum_add_distrib,sum_const,
    card_univ,nsmul_eq_mul,mul_one] at hh
  have hn : (0:ℝ) < Fintype.card X := by positivity
  apply le_trans _ (add_le_add le_rfl hs)
  unfold avg weight S
  apply le_of_mul_le_mul_right _ hn
  rw [add_mul,one_mul,div_mul_cancel₀ _ hn.ne',mul_assoc,sub_mul,one_mul,div_mul_cancel₀ _ hn.ne']
  exact hh

theorem rank_cutoff (r : ℕ) :
    128*r*(1+Real.exp (5/2)) ≤ Real.exp ((height r:ℝ)+12) := by
  have he : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have hh : (r:ℝ) ≤ Real.exp (height r) := by
    have ht : (r:ℝ) ≤ 2^height r := by exact_mod_cast (lt_two_height r).le
    apply ht.trans
    simpa [← Real.exp_natCast_mul] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) he (height r)
  have hp : (128:ℝ) ≤ Real.exp 7 := by
    have ha := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) he 7
    rw [← Real.exp_natCast_mul] at ha
    norm_num at ha
    exact ha
  have hs : 1+Real.exp (5/2) ≤ Real.exp 5 := by
    have hx := Real.exp_le_exp.mpr (by norm_num : (5:ℝ)/2 ≤ 4)
    have hu := Real.one_le_exp (by norm_num : (0:ℝ) ≤ 4)
    conv_rhs => rw [show (5:ℝ) = 1+4 by norm_num,Real.exp_add]
    nlinarith only [hx,hu,mul_le_mul_of_nonneg_right he (Real.exp_pos 4).le]
  exact (mul_le_mul (mul_le_mul hp hh (by positivity) (by positivity)) hs
    (by positivity) (by positivity)).trans_eq (by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring)

end LogRank.Signal
