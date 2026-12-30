import LanternConnected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

namespace Lantern

variable {p : ℕ} {G : Type*} [AddCommGroup G]

def total (p : ℕ) (T : Fin (width p) → G) (x : ℕ) :=
  ∑ i, if x.testBit i.val then T i else 0

def action (p : ℕ) (T : Fin (width p) → G) (q : ℕ → G) : Prop :=
  ∀ a b, ∀ i : Fin (width p), usable p a b i.val = true →
    let x := vertex p a b
    q (flip x i.val) = q x + if x.testBit i.val then -(T i) else T i

variable {T : Fin (width p) → G} {q : ℕ → G}

theorem toggle (T : Fin (width p) → G) (x : ℕ) (i : Fin (width p)) :
    total p T (flip x i.val) = total p T x +
      if x.testBit i.val then -(T i) else T i := by
  apply sub_eq_iff_eq_add'.mp
  unfold total
  rw [←Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [change,ite_eq_left rfl]
    cases (x.testBit i.val) <;> simp
  · intro j _ h
    have ne : i.val ≠ j.val := fun e => h (Fin.ext e.symm)
    simp only [change, ne, ↓reduceIte, sub_self]
  · intro h
    exact (h (Finset.mem_univ _)).elim

def origin (p : ℕ) (T : Fin (width p) → G) (q : ℕ → G) :=
  q (vertex p 1 1) - total p T (vertex p 1 1)

theorem propagate (h : action p T q) :
    closed p (fun x => q x = origin p T q + total p T x) := by
  intro a b i ok
  obtain ⟨z,_⟩ := Bool.and_eq_true_iff.mp ok
  have lt : i<width p := of_decide_eq_true (Bool.and_eq_true_iff.mp z).2
  have e := h a b ⟨i,lt⟩ ok
  dsimp only at e ⊢
  rw [e, toggle T _ (⟨i,lt⟩ : Fin (width p)),←add_assoc]
  simp

theorem formula (hp : rangeP p) (h : action p T q) :
    seen (fun x => q x = origin p T q + total p T x) (mask p) :=
  (orbit hp (propagate h) (sub_add_cancel _ _).symm).1

end Lantern
