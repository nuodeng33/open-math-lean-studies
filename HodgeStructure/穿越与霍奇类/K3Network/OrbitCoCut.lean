import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Abel

namespace OrbitCo

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable {n : ℕ}

def slope (a : K) (t : ℕ) (i : Fin n) (v : V) : V :=
  if i.val < t then v else a • v

def cut (a : K) (y : Fin n → V) (t : ℕ) : V :=
  ∑ i, slope a t i (y i)

theorem cutEnds (a : K) (y : Fin n → V) :
    cut a y 0 = a • cut a y n := by
  unfold cut
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp [slope, i.isLt]

theorem cutStep (a : K) (y : Fin n → V) (j : Fin n) :
    cut a y (j.val + 1) = cut a y j.val - (a - 1) • y j := by
  unfold cut
  have hh : (∑ i, (slope a (j.val + 1) i (y i) - slope a j.val i (y i))) =
      -((a - 1) • y j) := by
    rw [Finset.sum_eq_single j]
    · simp [slope, sub_smul]
    · intro i _ hij
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have he : i.val < j.val + 1 ↔ i.val < j.val := by omega
      simp [slope, he]
    · simp
  rw [Finset.sum_sub_distrib, sub_eq_iff_eq_add] at hh
  rw [hh]
  abel

def column (a : K) (R : Fin n → V →ₗ[K] V) (i : Fin n) (v : V) (j : Fin n) : V :=
  R j (slope a j.val i v) + if j = i then (a - 1) • v else 0

theorem row (a : K) (R : Fin n → V →ₗ[K] V) (y : Fin n → V) (j : Fin n) :
    (∑ i, column a R i (y i)) j = R j (cut a y j.val) + (a - 1) • y j := by
  rw [Finset.sum_apply]
  simp [column, cut, Finset.sum_add_distrib, map_sum]

end OrbitCo