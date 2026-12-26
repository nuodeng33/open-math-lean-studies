import PrefixRunSound
import PrefixBoundarySmall

open Polynomial MultiplicationBudget MultiplicationBudget.BudgetAsymptotics.Circuit
open MultiplicationBudget.ReverseBounds MultiplicationBudget.KhanBounds
open MultiplicationBudget.AlgebraicBoundary

namespace MF25.PrefixFreedom
open Screen
noncomputable section
variable {m L h : ℕ}

structure Exclusion (m L h : ℕ) : Prop where
  budget : 6 ≤ m
  floor : 8 ≤ L
  full : (m-1)^2+1 < L
  wide : (m-1)^2+(m-1) ≤ L+max 2 (12-h)
  check : Checked m L h

lemma basic_test (v : excludes m L h = true) : Checked m L h := by
  rw [Checked,Bool.or_eq_true]
  exact Or.inl v

lemma tight_test (v : excludesTight m L h = true) : Checked m L h := by
  rw [Checked,Bool.or_eq_true]
  exact Or.inr v

private lemma uncharged_history {K : Type} [Field K] [CharZero K]
    {b n : ℕ} {V : Space K} (H : History b n V) : PrefixHistory ℚ 12 b n V := by
  induction H with
  | start => exact .start
  | @step n V f g old left right bound fresh ih =>
    refine .step ih left right bound fresh ?_
    intro eq
    obtain ⟨_,_,s,_,_,df,cost⟩ := (history_budget old).data
    refine ⟨s,df,?_⟩
    have card : s.card ≤ 12 := by rw [eq] at cost;omega
    have rk := (AlgebraicIndependent.matroid ℚ K).eRk_le_encard (s:Set K)
    rw [Set.encard_coe_eq_coe_finsetCard] at rk
    exact rk.trans (by exact_mod_cast card)

/-- Paying zero extra loss at the fourth cut gives an absolute bound for
the unrestricted algebraic degree, without a reality or density hypothesis. -/
theorem Exclusion.upper_D (E : Exclusion m L 12) : D m < L := by
  by_contra! hD
  obtain ⟨K,_,_,p,k,V,hk,H,hp,hd,hi⟩ := (point_at_D m).history
  have big := E.full.trans_le hD
  have eq : k=m := by
    by_contra ne
    have h₁ := Nat.pow_le_pow_left (show k≤m-1 by omega) 2
    have h₂ := (history_budget H).upper hp hi
    omega
  subst k
  exact checked_excludes E.check E.budget E.floor hD big E.wide (uncharged_history H) hp hd hi

/-- Absolute algebraic obstruction at eight products. The source model
allows every real program with at most eight multiplications and places
no cap on intermediate degrees. -/
theorem D_eight_le56 : MultiplicationBudget.AlgebraicBoundary.D 8 ≤ 56 := by
  have upper : D 8 < 57 :=
    Exclusion.upper_D ⟨by decide,by decide,by decide,by decide,tight_test upperEight⟩
  exact Nat.le_of_lt_succ upper

theorem D_nine_le72 : MultiplicationBudget.AlgebraicBoundary.D 9 ≤ 72 := by
  have upper : D 9 < 73 :=
    Exclusion.upper_D ⟨by decide,by decide,by decide,by decide,tight_test upperNine⟩
  exact Nat.le_of_lt_succ upper

#print axioms D_eight_le56
#print axioms D_nine_le72
end
end MF25.PrefixFreedom
