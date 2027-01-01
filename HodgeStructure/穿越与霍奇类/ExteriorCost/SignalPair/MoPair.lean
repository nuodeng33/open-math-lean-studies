import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace SignalPair
open Finset
variable {I : Type} [Fintype I]

def Sgn (c : I → ℤ) := ∀ i, c i = 1 ∨ c i = -1

def readout (A B : I → I → ℤ) (x y : I → ℤ) (i : I) : ℤ :=
  ∑ j, (A i j * x j + B i j * y j)

def Rows (A B : I → I → ℤ) (h J : ℤ) : Prop :=
  (∀ i j, |A i j| ≤ h ∧ |B i j| ≤ h ∧
       A i j % 2 = h % 2 ∧ B i j % 2 = h % 2) ∧
  (∀ i, ∑ j, (A i j + B i j) = J) ∧ J ≠ 0 ∧
  ∀ (x y : I → ℤ), (∀ i, readout A B x y i = 0) →
    (∀ i, readout A B y x i = 0) → ∀ i, x i = 0 ∧ y i = 0

def Gives (A B : I → I → ℤ) (x y c : I → ℤ) (v : ℤ) : Prop :=
  (∀ i, |x i| ≤ 1 ∧ |y i| ≤ 1) ∧
  (∀ i, readout A B x y i + v = c i) ∧
  (∀ i, readout A B y x i + v = - c i)

def AllTypes (A B : I → I → ℤ) (r : ℤ) : Prop :=
  ∀ c, Sgn c → ∃ x y v, |v| ≤ r ∧ Gives A B x y c v

variable {A B : I → I → ℤ} {J h : ℤ}

theorem level_sum (H : Rows A B h J) (x y : I → ℤ)
    (a : ℤ) (hx : ∀ i, readout A B x y i + readout A B y x i = a) (i : I) :
    J * (x i + y i) = a := by
  let w := fun j => J * (x j + y j) - a
  have hzero : ∀ i, readout A B w w i = 0 := by
    intro k
    calc
      readout A B w w k = J * (readout A B x y k + readout A B y x k)
             - a * ∑ j, (A k j + B k j) := by
        unfold readout
        rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_sub_distrib]
        apply sum_congr rfl
        intro j _
        unfold w
        ring
      _ = 0 := by rw [H.2.1 k, hx k]; ring
  exact sub_eq_zero.mp (H.2.2.2 w w hzero hzero i).1

theorem diff (A B : I → I → ℤ) (x y : I → ℤ) (i : I) :
    ∑ j, (A i j - B i j) * (x j - y j) =
      readout A B x y i - readout A B y x i := by
  unfold readout
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  ring

end SignalPair
