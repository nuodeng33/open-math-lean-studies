import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Ring

/-! Block column sums in the gluing derivative of torsion-reader. -/

namespace SeamTrace

variable {R : Type*} [Ring R]

def tot (f : ℕ → R) : ℕ → R
  | 0 => 0
  | i+1 => tot f i + f i

def toe (n : ℕ → R) (i j : ℕ) : R :=
  if j ≤ i then n (i-j) else 0

def first (n z : ℕ → R) : R := n 1 * z 0 + n 0 * z 1

theorem tot_plus (f g : ℕ → R) (a : ℕ) :
    tot (fun i => f i + g i) a = tot f a + tot g a := by
  induction a with
  | zero => simp [tot]
  | succ a ih =>
    simp only [tot,ih]
    exact add_add_add_comm _ _ _ _

theorem tot_zero (a : ℕ) : tot (fun _ => (0 : R)) a = 0 := by
  induction a <;> simp_all [tot]

theorem point (x : R) (j a : ℕ) :
    tot (fun i => if i=j then x else 0) a = if j<a then x else 0 := by
  induction a with
  | zero => simp [tot]
  | succ a ih =>
    rw [tot,ih]
    split_ifs <;> first | omega | simp

theorem entry (n z : ℕ → R) (i j : ℕ) :
    toe n i j * toe z (j+1) i =
       (if i=j then n 0 * z 1 else 0) +
       (if i=j+1 then n 1 * z 0 else 0) := by
  by_cases h : i=j
  · subst i
    simp [toe]
  by_cases g : i=j+1
  · subst i
    simp [toe]
  unfold toe
  split_ifs <;> first | omega | simp

theorem diagonal (n z : ℕ → R) (a j : ℕ) (hj : j+1 < a) :
    tot (fun i => toe n i j * toe z (j+1) i) a = first n z := by
  simp_rw [entry]
  rw [tot_plus,point,point,ite_eq_left (show j<a by omega),ite_eq_left hj,first,add_comm]

end SeamTrace
