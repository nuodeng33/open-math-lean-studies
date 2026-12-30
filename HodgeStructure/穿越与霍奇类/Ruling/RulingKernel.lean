import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace RulingTrace
open Finset Equiv
noncomputable section

variable {G : Type*} [AddCommGroup G]

structure Phase (G : Type*) [AddCommGroup G] where
  eval : G → ℤˣ
  pair : ∀ x y, eval (x + y) = eval x * eval y

theorem phase_zero (c : Phase G) : c.eval 0 = 1 := by
  have h := c.pair 0 0
  rw [zero_add,Int.units_mul_self] at h
  exact h

theorem phase_neg (c : Phase G) (x : G) : c.eval (-x) = c.eval x := by
  have h := c.pair (-x) x
  rw [neg_add_cancel, phase_zero] at h
  exact mul_right_cancel (h.symm.trans (Int.units_mul_self (c.eval x)).symm)

variable {X : Type*} [Fintype G] (c : Phase G) (T : G → Equiv.Perm X)

def sweep (g : X → ℤ) (x : X) :=
  ∑ a : G, (c.eval a : ℤ) * g (T a x)

theorem eigen (h : ∀ a b x, T a (T b x) = T (a+b) x) (g : X → ℤ)
    (b : G) (x : X) :
    sweep c T g (T b x) = (c.eval b : ℤ) * sweep c T g x := by
  unfold sweep
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.addRight b)
  intro a
  rw [h,show Equiv.addRight b a = a+b from rfl,c.pair,Units.val_mul]
  have he : (c.eval b : ℤ) * c.eval b = 1 := by
    rw [← Units.val_mul,Int.units_mul_self]
    rfl
  calc
    _ = ((c.eval b : ℤ) * c.eval b) * ((c.eval a : ℤ) * g (T (a+b) x)) := by rw [he,one_mul]
    _ = _ := by ring

variable [Fintype X]

theorem square_sum (h : ∀ a b x, T a (T b x) = T (a+b) x) (g : X → ℤ) :
    ∑ x, (sweep c T g x)^2 =
      (Fintype.card G : ℤ) * (∑ x, g x * sweep c T g x) := by
  calc
    _ = ∑ x, ∑ a, ((c.eval a : ℤ) * g (T a x)) * sweep c T g x := by
      refine sum_congr rfl fun x _ => ?_
      rw [sq,← Finset.sum_mul]
      rfl
    _ = ∑ _a : G, ∑ x, g x * sweep c T g x := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      apply Fintype.sum_equiv (T a)
      intro x
      rw [eigen c T h]
      ring
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

theorem positive (h : ∀ a b x, T a (T b x) = T (a+b) x) (g : X → ℤ)
    {x : X} (hx : sweep c T g x ≠ 0) :
    0 < ∑ y, g y * sweep c T g y := by
  have hh : 0 < ∑ y, (sweep c T g y)^2 :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨x,mem_univ _,sq_pos_of_ne_zero hx⟩
  rw [square_sum c T h] at hh
  exact pos_of_mul_pos_right hh (by positivity)

end
end RulingTrace
