import Mathlib.Data.List.GetD
import OrderedB.Centered
import SixthRatJetSound
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.IntervalCases

namespace MultiplicationBudget.BRowBridge
open Polynomial OrderedB
noncomputable section
set_option maxHeartbeats 680000
variable {A : Type} [CommRing A]

/-- Coefficient list in increasing degree. -/
def slotPoly : List A → A[X]
  | [] => 0
  | a::xs => C a + slotPoly xs * X

lemma slotPoly_coeff (xs : List A) (i : ℕ) : (slotPoly xs).coeff i = xs.getD i 0 := by
  induction xs generalizing i with
  | nil => simp [slotPoly]
  | cons a xs ih =>
    cases i with
    | zero => simp [slotPoly]
    | succ i =>
      rw [slotPoly,coeff_add,coeff_C,ite_eq_right (Nat.succ_ne_zero _),zero_add,
        coeff_mul_X,ih]
      rfl

lemma slotPoly_natDegree_bound (xs : List A) (m : ℕ) (h : xs.length ≤ m+1) :
    (slotPoly xs).natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [slotPoly_coeff,List.getD_eq_default _ _ (by omega)]

lemma slotPoly_centered [Nontrivial A] (xs : List A) (m : ℕ) (hm : 0 < m)
    (hl : xs.length ≤ m+1) (ht : xs.getD m 0 = 1) (hc : xs.getD (m-1) 0 = 0) :
    Centered (slotPoly xs) m := by
  have hd : (slotPoly xs).natDegree = m := by
    refine le_antisymm (slotPoly_natDegree_bound xs m hl) (le_natDegree_of_ne_zero ?_)
    rw [slotPoly_coeff,ht]
    exact one_ne_zero
  refine ⟨?_,hd,?_⟩
  · rw [Monic,leadingCoeff,hd,slotPoly_coeff,ht]
  · rw [nextCoeff_of_natDegree_pos (by omega),hd,slotPoly_coeff,hc]

#print axioms slotPoly_coeff
#print axioms slotPoly_centered
end
end MultiplicationBudget.BRowBridge
