import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

noncomputable section
open Finset
namespace SlotCharge

abbrev Word (ι : Type) := ι → Bool

variable {ι : Type} [DecidableEq ι]

def sign (a : Bool) : ℝ := if a then 1 else -1

def ch (s : Finset ι) (x : Word ι) : ℝ := ∏ i ∈ s, sign (x i)

theorem signSquare (a : Bool) : sign a * sign a = 1 := by cases a <;> norm_num [sign]

omit [DecidableEq ι] in
theorem chSquare (s : Finset ι) (x : Word ι) : ch s x * ch s x = 1 := by
  simp [ch,← Finset.prod_mul_distrib,signSquare]

def toggle (i : ι) (x : Word ι) : Word ι := fun j => if j = i then !(x j) else x j

def swapBit (i : ι) : Word ι ≃ Word ι where
  toFun := toggle i
  invFun := toggle i
  left_inv := by intro x; funext j; by_cases h : j = i <;> simp [toggle,h]
  right_inv := by intro x; funext j; by_cases h : j = i <;> simp [toggle,h]

theorem shift (s : Finset ι) (i : ι) (x : Word ι) :
    ch s (toggle i x) = (if i ∈ s then (-1 : ℝ) else 1) * ch s x := by
  have h (j : ι) : sign (toggle i x j) =
      (if j = i then (-1:ℝ) else 1) * sign (x j) := by
    by_cases e : j = i
    · rw [toggle,ite_eq_left e,ite_eq_left e]
      cases x j <;> norm_num [sign]
    · simp [toggle,e]
  simp only [ch,h,Finset.prod_mul_distrib]
  rw [Finset.prod_ite_eq' s i (fun _ => (-1:ℝ))]

variable [Fintype ι]

theorem gone (f : Word ι → ℝ) (i : ι) (h : ∀ x, f (toggle i x) = - f x) :
    ∑ x, f x = 0 := by
  have e : ∑ x, f (toggle i x) = ∑ x, f x := (swapBit i).sum_comp f
  simp only [h,sum_neg_distrib] at e
  linarith

theorem mean {s : Finset ι} (hs : s.Nonempty) : ∑ x, ch s x = 0 := by
  obtain ⟨i,hi⟩ := hs
  exact gone _ i (fun x => by rw [shift,ite_eq_left hi,neg_one_mul])

theorem orth {s t : Finset ι} (hst : s ≠ t) : ∑ x, ch s x * ch t x = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, ¬ (i ∈ s ↔ i ∈ t) := by
    by_contra! hh
    exact hst (Finset.ext hh)
  apply gone _ i
  intro x
  by_cases a : i ∈ s <;> by_cases b : i ∈ t <;> simp_all [shift]

end SlotCharge
