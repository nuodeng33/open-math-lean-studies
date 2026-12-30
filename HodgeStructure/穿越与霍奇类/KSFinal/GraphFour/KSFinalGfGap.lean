import KSFinalGfStars
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace KSFinal
namespace GraphFour

open Finset CarrierUnion

namespace Counts

/-- After the first occurrence of every edge has been fixed, all
remaining choices are bounded by the total Betti number per copy.
The factorial common to both sides is omitted here. -/
def excess (s h : ℕ) :=
  (4*s+h).choose h * (256*(16+72*(4*s)))^h

theorem crude (s h : ℕ) (p : 0 < s) : excess s h ≤ (2^19*s^2)^h := by
  unfold excess
  refine (Nat.mul_le_mul_right _ (Nat.choose_add_le_add_one_pow (4*s) h)).trans ?_
  rw [← mul_pow]
  apply Nat.pow_le_pow_left
  have i : 4*s+1 ≤ 5*s := by omega
  have j : 256*(16+72*(4*s)) ≤ 77824*s := by omega
  refine (Nat.mul_le_mul i j).trans ?_
  rw [show 5*s*(77824*s) = 389120*s^2 by ring]
  exact Nat.mul_le_mul_right _ (by decide)

theorem grow_exp (h : ℕ) : (33 + 4*h)*h < 2^(2*h+6) := by
  have h1 : 37*(h+1)^2 ≤ 2^(2*h+6) := by
    induction h with
    | zero => decide
    | succ h ih =>
      rw [show 2*(h+1)+6 = (2*h+6)+2 by omega,pow_add]
      exact le_trans (by
        rw [mul_assoc,← mul_pow]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        : 37*(h+1+1)^2 ≤ 37*(h+1)^2*2^2)
        (Nat.mul_le_mul_right _ ih)
  nlinarith

theorem eight (m : ℕ) : 2^(2*m)*2^m ≤ 3^(2*m) := by
  rw [pow_mul,← mul_pow,pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

/-- Explicitly, 2^(2h+7) disjoint stars already force a gap beyond h. -/
theorem growing_gap (h : ℕ) :
    ∃ s : ℕ, s = 2^(2*h+7) ∧
      (4*s).factorial * 2^s * excess s h < (4*s).factorial * 3^s := by
  let s : ℕ := 2^(2*h+7)
  let m : ℕ := 2^(2*h+6)
  have e : s = 2*m := by
    unfold s m
    rw [show 2*h+7 = (2*h+6)+1 by omega,pow_succ,Nat.mul_comm]
  have a : excess s h < 2^m := by
    refine lt_of_le_of_lt (crude s h (by unfold s; positivity)) ?_
    change (2^19*(2^(2*h+7))^2)^h < _
    rw [← pow_mul,← pow_add,← pow_mul]
    apply Nat.pow_lt_pow_right (by decide : 1 < 2)
    rw [show 19+(2*h+7)*2 = 33+4*h by omega]
    exact grow_exp h
  refine ⟨s,rfl,?_⟩
  rw [mul_assoc]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.factorial_pos _)
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left a (by positivity))
    (by rw [e]; exact eight m)

end Counts

end GraphFour
end KSFinal
