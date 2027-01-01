import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Finite homogeneous bases. A repeated coordinate is allowed precisely
on the parity opposite to that of the floor. -/
noncomputable section
namespace VolumeWreath

structure Palette where
  A : Type
  fin : Fintype A
  grade : A → ℕ
  a : ℕ
  floor : ∀ x, a ≤ grade x

attribute [instance] Palette.fin

namespace Palette

variable (p : Palette)

def low (x : p.A) : ℕ := if p.grade x = p.a then 1 else 0

def r : ℕ := ∑ x, p.low x

def Word (k : ℕ) := {u : p.A → ℕ //
  (∑ x, u x) = k ∧ ∀ x, p.grade x % 2 = p.a % 2 → u x ≤ 1}

variable {p} {k : ℕ}

def count (w : p.Word k) : p.A → ℕ := w.1

theorem size (w : p.Word k) : ∑ x, count w x = k := w.2.1

theorem simple (w : p.Word k) (x : p.A)
    (h : p.grade x % 2 = p.a % 2) : count w x ≤ 1 := w.2.2 x h

theorem ext_count {u v : p.Word k} (h : ∀ x, count u x = count v x) : u = v :=
  Subtype.ext (funext h)

theorem bounded (w : p.Word k) (x : p.A) : count w x ≤ k := by
  apply le_trans (b := ∑ i, count w i) _ (size w).le
  exact Finset.single_le_sum (f := count w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)

def encode (w : p.Word k) (x : p.A) : Fin (k+1) := ⟨count w x, Nat.lt_succ_of_le (bounded w x)⟩

noncomputable instance wordFinite (p : Palette) (k : ℕ) : Fintype (p.Word k) := by
  classical
  apply Fintype.ofInjective (encode (p := p) (k := k))
  intro u v h
  apply ext_count
  intro x
  exact congrArg Fin.val (congrFun h x)

def weight (w : p.Word k) : ℕ := ∑ x, count w x * p.grade x

def excess (w : p.Word k) (x : p.A) : ℕ := count w x * (p.grade x - p.a)

theorem split (w : p.Word k) : weight w = k * p.a + ∑ x, excess w x := by
  calc
    weight w = ∑ x, (count w x * p.a + excess w x) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [excess, ← Nat.mul_add, Nat.add_sub_of_le (p.floor i)]
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, size]

end Palette
end VolumeWreath
