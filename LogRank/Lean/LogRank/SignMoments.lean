module

public import LogRank.SignFlip

/-! Second moments, fourth moments and exact cross correlations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SignTest

open Finset LogRank.Positive
variable {I : Type} [Fintype I] [DecidableEq I]

theorem paired_fourth {i : I} {S : Finset I} (hi : i ∉ S) (a : I → ℝ) :
    ∑ e, (probe (insert i S) a e)^4 =
      (Fintype.card (I → Bool):ℝ)*(a i)^4 +
      6*a i^2*(∑ e, (probe S a e)^2) + ∑ e, (probe S a e)^4 := by
  have hh := paired_sum i (fun e => (probe (insert i S) a e)^4)
  have he (e : I → Bool) :
      (probe (insert i S) a e)^4 + (probe (insert i S) a (invert i e))^4 =
      2*((a i)^4+6*a i^2*(probe S a e)^2+(probe S a e)^4) := by
    rw [(probe_pair hi a e).1,(probe_pair hi a e).2]
    cases e i <;> norm_num [sign] <;> ring
  simp_rw [he] at hh
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,
    card_univ,nsmul_eq_mul] at hh
  linarith

theorem second (a : I → ℝ) (S : Finset I) :
    ∑ e, (probe S a e)^2 = (Fintype.card (I → Bool):ℝ) * ∑ i ∈ S, a i ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp [probe]
  | @insert i S hi ih => rw [paired_second hi,ih,sum_insert hi,mul_add]

theorem fourth (a : I → ℝ) (S : Finset I) :
    ∑ e, (probe S a e)^4 ≤ 3*(Fintype.card (I → Bool):ℝ)*(∑ i ∈ S, a i ^ 2)^2 := by
  induction S using Finset.induction_on with
  | empty => simp [probe]
  | @insert i S hi ih =>
    rw [paired_fourth hi,second,sum_insert hi]
    have hn : 0 ≤ (Fintype.card (I → Bool):ℝ) * a i ^ 4 := by positivity
    linarith only [hn,ih]

theorem cross (a b : I → ℝ) :
    ∑ e, probe univ a e * probe univ b e =
      (Fintype.card (I → Bool):ℝ) * ∑ i, a i*b i := by
  have ht := second (a+b) univ
  have hp (e : I → Bool) : probe univ (a+b) e =
      probe univ a e + probe univ b e := by simp [probe,mul_add,sum_add_distrib]
  simp only [hp,Pi.add_apply,add_sq,sum_add_distrib,mul_assoc,← mul_sum,second] at ht
  linarith

end LogRank.SignTest
