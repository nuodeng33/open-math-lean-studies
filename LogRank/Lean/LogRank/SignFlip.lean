module

public import LogRank.CorrectionCost

/-!
An elementary finite-sign averaging argument. All experiments are
exact sums over a Boolean cube. No random generator is used.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SignTest

open Finset LogRank.Positive

variable {I : Type} [Fintype I] [DecidableEq I]

def probe (S : Finset I) (a : I → ℝ) (e : I → Bool) := ∑ i ∈ S, sign (e i)*a i

def invert (i : I) (e : I → Bool) (j : I) := if j = i then !(e j) else e j

omit [Fintype I] in
theorem invert_twice (i : I) : Function.Involutive (invert i) := by
  intro e
  funext j
  by_cases h : j = i <;> simp [invert,h]

theorem paired_sum (i : I) (w : (I → Bool) → ℝ) :
    2*(∑ e, w e) = ∑ e, (w e + w (invert i e)) := by
  have ht : ∑ e, w e = ∑ e, w (invert i e) :=
    Fintype.sum_equiv ((invert_twice i).toPerm _) _ _ (fun e => congrArg w ((invert_twice i e).symm))
  rw [sum_add_distrib,← ht,two_mul]

omit [Fintype I] in
theorem probe_pair {i : I} {S : Finset I} (hi : i ∉ S)
    (a : I → ℝ) (e : I → Bool) :
    probe (insert i S) a e = sign (e i)*a i+probe S a e ∧
    probe (insert i S) a (invert i e) = -(sign (e i)*a i)+probe S a e := by
  have ht : probe S a (invert i e) = probe S a e := by
    apply sum_congr rfl
    intro j hj
    have hn : j ≠ i := fun h => hi (h ▸ hj)
    simp only [invert,ite_eq_right hn]
  have hs (e : I → Bool) : probe (insert i S) a e = sign (e i)*a i+probe S a e :=
    sum_insert hi
  refine ⟨hs e,?_⟩
  rw [hs,ht]
  cases hx : e i <;> simp [invert,hx,sign]

theorem paired_second {i : I} {S : Finset I} (hi : i ∉ S) (a : I → ℝ) :
    ∑ e, (probe (insert i S) a e)^2 =
      (Fintype.card (I → Bool):ℝ)*(a i)^2 + ∑ e, (probe S a e)^2 := by
  have hh := paired_sum i (fun e => (probe (insert i S) a e)^2)
  have he (e : I → Bool) :
      (probe (insert i S) a e)^2 + (probe (insert i S) a (invert i e))^2 =
      2*((a i)^2+(probe S a e)^2) := by
    rw [(probe_pair hi a e).1,(probe_pair hi a e).2]
    cases e i <;> norm_num [sign] <;> ring
  simp_rw [he] at hh
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hh
  linarith

end LogRank.SignTest
