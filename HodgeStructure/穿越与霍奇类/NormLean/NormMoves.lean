import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Ring

namespace NormTensor

open Finset
noncomputable section

variable {k n : ℕ} {R : Type*} [CommRing R]

abbrev Word (k n : ℕ) := Fin k → Fin n
abbrev Coeff (k n : ℕ) (R : Type*) := Word k n → R

def occ (x : Word k n) (i : Fin n) : Finset (Fin k) := univ.filter fun p => x p = i

@[simp] theorem mem_occ {x : Word k n} {i : Fin n} {p : Fin k} :
    p ∈ occ x i ↔ x p = i := by simp [occ]

def step (i j : Fin n) (p : Fin k) (c : Coeff k n R) : Coeff k n R :=
  fun x => if x p = i then c (Function.update x p j) else 0

def move (i j : Fin n) (c : Coeff k n R) : Coeff k n R :=
  fun x => ∑ p, step i j p c x

theorem move_eval (i j : Fin n) (c : Coeff k n R) (x : Word k n) :
    move i j c x = ∑ p ∈ occ x i, c (Function.update x p j) := by
  simp [move, occ, step, sum_filter]

def Killed (c : Coeff k n R) (i j : Fin n) : Prop := ∀ x, move i j c x = 0
def KilledAll (c : Coeff k n R) : Prop := ∀ i j, i ≠ j → Killed c i j

theorem comm_step (i j a b : Fin n) (p q : Fin k) (c : Coeff k n R) (x : Word k n) :
    step i j p (step a b q c) x - step a b q (step i j p c) x =
      if p = q then
        (if j = a then step i b p c x else 0) - (if b = i then step a j p c x else 0)
      else 0 := by
  by_cases h : p = q
  · subst q
    simp only [step, Function.update_self, Function.update_idem, ite_true]
    split_ifs <;> rfl
  · simp only [step, Function.update_of_ne h, Function.update_of_ne (Ne.symm h),
        Function.update_comm h, ite_eq_right h]
    split_ifs <;> simp

theorem step_move (i j a b : Fin n) (p : Fin k) (c : Coeff k n R) (x : Word k n) :
    step i j p (move a b c) x = ∑ q, step i j p (step a b q c) x := by
  by_cases h : x p = i <;> simp [step, move, h]

theorem comm_move (i j a b : Fin n) (c : Coeff k n R) (x : Word k n) :
    move i j (move a b c) x - move a b (move i j c) x =
      (if j = a then move i b c x else 0) - (if b = i then move a j c x else 0) := by
  unfold move
  change (∑ p, step i j p (move a b c) x) - (∑ q, step a b q (move i j c) x) = _
  simp only [step_move]
  rw [sum_comm (f := fun q p => step a b q (step i j p c) x), ←sum_sub_distrib]
  conv_lhs =>
    enter [2, p]
    rw [←sum_sub_distrib]
    simp only [comm_step, Fintype.sum_ite_eq]
  by_cases h : j = a <;> by_cases g : b = i <;> simp [h, g, sum_sub_distrib]

theorem move_zero (i j : Fin n) (c : Coeff k n R) (h : ∀ x, c x = 0) (x : Word k n) :
    move i j c x = 0 := by simp [move_eval, h]

theorem splice {i j l : Fin n} {c : Coeff k n R} (a : Killed c i j) (b : Killed c j l)
    (ne : i ≠ l) : Killed c i l := by
  intro x
  have h := comm_move i j j l c x
  rw [move_zero _ _ _ b, move_zero _ _ _ a, ite_eq_left rfl, ite_eq_right (Ne.symm ne),
      sub_zero, sub_zero] at h
  exact h.symm

inductive Chain (G : Fin n → Fin n → Prop) : Fin n → Fin n → Prop
  | nil (i) : Chain G i i
  | snoc {i j l} : Chain G i j → G j l → Chain G i l

theorem along {G : Fin n → Fin n → Prop} {c : Coeff k n R}
    (he : ∀ i j, G i j → Killed c i j) {i j : Fin n} (h : Chain G i j)
    (hne : i ≠ j) : Killed c i j := by
  induction h with
  | nil => exact (hne rfl).elim
  | @snoc j l _ e ih =>
    by_cases eq : i = j
    · subst j
      exact he i l e
    · exact splice (ih eq) (he j l e) hne

theorem spread {G : Fin n → Fin n → Prop} {c : Coeff k n R}
    (hc : ∀ i j, Chain G i j) (he : ∀ i j, G i j → Killed c i j) :
    KilledAll c := fun i j h => along he (hc i j) h

theorem diagonal (i : Fin n) (c : Coeff k n R) (x : Word k n) :
    move i i c x = ((occ x i).card : R) * c x := by
  rw [move_eval]
  calc
    _ = ∑ _p ∈ occ x i, c x := by
      apply sum_congr rfl
      intro p hp
      rw [← mem_occ.mp hp, Function.update_eq_self]
    _ = _ := by simp [nsmul_eq_mul]

def Balanced (x : Word k n) := ∀ i j, (occ x i).card = (occ x j).card

variable [IsDomain R] [CharZero R]

theorem balanced {c : Coeff k n R} (ha : KilledAll c) {x : Word k n}
    (hx : c x ≠ 0) : Balanced x := by
  intro i j
  by_cases e : i = j
  · rw [e]
  have h := comm_move i j j i c x
  rw [move_zero _ _ _ (ha j i (Ne.symm e)), move_zero _ _ _ (ha i j e),
      ite_eq_left rfl, ite_eq_left rfl, sub_zero, diagonal, diagonal] at h
  have hr := mul_right_cancel₀ hx (sub_eq_zero.mp h.symm)
  exact Nat.cast_injective hr

end
end NormTensor
