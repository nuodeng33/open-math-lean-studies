import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace KSFinal
namespace SupportLimit

open Finset

variable {d B : ℕ}

def digits (B : ℕ) (u : Fin d → ℕ) := ∑ i, u i * B^(i:ℕ)

theorem head (x : Fin (d+1) → ℕ) :
    digits B x = x 0 + B*digits B (Fin.tail x) := by
  unfold digits
  rw [Fin.sum_univ_succ,mul_sum]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,Fin.tail]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem bounded (x : Fin d → ℕ) (h : ∀ i, x i < B) : digits B x < B^d := by
  induction d with
  | zero => simp [digits]
  | succ d ih =>
    have e := Nat.mul_le_mul_left B (ih (Fin.tail x) (fun i => h i.succ))
    rw [Nat.mul_succ] at e
    rw [head,pow_succ']
    have := h 0
    omega

theorem injective (x y : Fin d → ℕ)
    (p : ∀ i, x i < B) (q : ∀ i, y i < B) (e : digits B x = digits B y) :
    x = y := by
  induction d with
  | zero => exact Subsingleton.elim _ _
  | succ d ih =>
    rw [head,head] at e
    have k := congrArg (fun a => a%B) e
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (p 0),Nat.mod_eq_of_lt (q 0)] at k
    have r : digits B (Fin.tail x) = digits B (Fin.tail y) := by
      rw [k] at e
      exact Nat.eq_of_mul_eq_mul_left (by have := p 0; omega) (Nat.add_left_cancel e)
    have z := ih (Fin.tail x) (Fin.tail y) (fun i => p i.succ) (fun i => q i.succ) r
    rw [← Fin.cons_self_tail x,← Fin.cons_self_tail y,k,z]

abbrev Exponent (d : ℕ) := ℕ × (Fin d → ℕ)

def weight (B : ℕ) (p : Exponent d) := B^d * p.1 + digits B p.2

theorem different (h : 0 < B) (p q : Exponent d)
    (a : ∀ i, p.2 i < B) (b : ∀ i, q.2 i < B) (e : weight B p = weight B q) :
    p = q := by
  have f := congrArg (fun u => u % B^d) e
  simp only [weight,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (bounded _ a),
    Nat.mod_eq_of_lt (bounded _ b)] at f
  have g := injective _ _ a b f
  unfold weight at e
  rw [g] at e
  exact Prod.ext (Nat.eq_of_mul_eq_mul_left (pow_pos h d) (Nat.add_right_cancel e)) g

end SupportLimit
end KSFinal
