import SupportTrace
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Abel

/-! A finite summation identity for the three operators in the triangle. -/
namespace RelativeDescent
open Finset

variable {V W K : Type*} [AddCommGroup V] [AddCommGroup W] [AddCommGroup K]

abbrev Grid (V : Type*) := ℕ → ℕ → V

def back (v : ℕ → W) (i : ℕ) : W := if i = 0 then 0 else v (i-1)

theorem shift (B : V →+ W →+ K) (u : ℕ → V) (v : ℕ → W)
    (q : ℕ) (endZero : v q = 0) :
    ∑ i ∈ range (q+1), B (u i) (back v i) =
      ∑ i ∈ range (q+1), B (u (i+1)) (v i) := by
  rw [sum_range_succ', sum_range_succ (f := fun i ↦ B (u (i+1)) (v i))]
  simp [back, endZero]

structure GridAdjoint (D : Differential V) (W K : Type*) [AddCommGroup W] [AddCommGroup K] where
  B : V →+ W →+ K
  starD : W →+ W
  starT : W →+ W
  starC : W →+ W
  hd : ∀ a b, B (D.d a) b = B a (starD b)
  ht : ∀ a b, B (D.t a) b = B a (starT b)
  hc : ∀ a b, B (D.c a) b = B a (starC b)

namespace GridAdjoint
variable {D : Differential V} (B : GridAdjoint D W K)

def value (q : ℕ) (x : Grid V) (y : Grid W) : K :=
  ∑ p ∈ range (q+1), ∑ k ∈ range (q+1), B.B (x p k) (y p k)

def adj (y : Grid W) (p k : ℕ) : W :=
  B.starD (y p k) + back (fun i ↦ B.starT (y p i)) k -
    back (fun i ↦ B.starC (y i k)) p

theorem sumShiftT (x : Grid V) (y : Grid W) (q : ℕ) (last : ∀ p, y p q = 0) :
    ∑ p ∈ range (q+1), ∑ k ∈ range (q+1),
      B.B (x p k) (back (fun i ↦ B.starT (y p i)) k) =
    ∑ p ∈ range (q+1), ∑ k ∈ range (q+1), B.B (D.t (x p (k+1))) (y p k) := by
  apply sum_congr rfl
  intro p _
  simp only [B.ht]
  exact shift _ _ _ q (by simp [last])

theorem sumShiftC (x : Grid V) (y : Grid W) (q : ℕ) (last : ∀ k, y q k = 0) :
    ∑ p ∈ range (q+1), ∑ k ∈ range (q+1),
      B.B (x p k) (back (fun i ↦ B.starC (y i k)) p) =
    ∑ p ∈ range (q+1), ∑ k ∈ range (q+1), B.B (D.c (x (p+1) k)) (y p k) := by
  conv => lhs; rw [sum_comm]
  conv => rhs; rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp only [B.hc]
  exact shift _ (fun p ↦ x p k) (fun i ↦ B.starC (y i k)) q (by simp [last])

def change (D : Differential V) (x : Grid V) (p k : ℕ) : V :=
  D.d (x p k) + D.t (x p (k+1)) - D.c (x (p+1) k)

theorem summation (x : Grid V) (y : Grid W) (q : ℕ)
    (lastT : ∀ p, y p q = 0) (lastC : ∀ k, y q k = 0) :
    B.value q x (B.adj y) = B.value q (change D x) y := by
  simp only [value, adj, change, map_sub, map_add, AddMonoidHom.add_apply,
    AddMonoidHom.sub_apply, sum_sub_distrib, sum_add_distrib]
  rw [B.sumShiftT x y q lastT, B.sumShiftC x y q lastC]
  simp only [B.hd]

end GridAdjoint
end RelativeDescent
