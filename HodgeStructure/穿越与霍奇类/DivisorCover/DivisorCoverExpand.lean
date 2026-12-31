import DivisorCoverSolve
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

namespace DivisorCover
open Finset

variable {A V : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup V] [Module ℚ V]

def row (h i : ℕ) (B : ℚ) : ℚ :=
  (h.choose i : ℚ) + B * if i=0 then 0 else (h.choose (i-1) : ℚ)

theorem expansion (P : A →ₗ[ℚ] V) (w l : A) (x q : ℚ) (p : ℕ) :
    P ((w + ((-x)*q) • l)^p) = ∑ j ∈ range (p+1),
      ((p.choose j : ℚ) * ((-x)*q)^(p-j)) • P (w^j * l^(p-j)) := by
  rw [add_pow,map_sum]
  apply sum_congr rfl
  intro j _
  rw [smul_pow,mul_smul_comm,← Nat.cast_comm,← nsmul_eq_mul,
    map_nsmul,map_smul,mul_smul,Nat.cast_smul_eq_nsmul]

theorem combine (p h j : ℕ) (hj : j ∈ range (p+1)) (x B q : ℚ) :
    ((p.choose j : ℚ) * ((-x)*q)^(p-j)) * (q^j * row h j B) =
    q^p * ((p.choose j : ℚ) * (-x)^(p-j) * row h j B) := by
  have ha : p-j+j=p := Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hj))
  have hq : q^(p-j) * q^j = q^p := by rw [← pow_add,ha]
  rw [mul_pow]
  calc
    _ = (q^(p-j) * q^j) * ((p.choose j : ℚ) * (-x)^(p-j) * row h j B) := by ring
    _ = _ := by rw [hq]

theorem only_top (p : ℕ) (x q : ℚ) (z : V) :
    (∑ j ∈ range (p+1), ((p.choose j : ℚ) * ((-x)*q)^(p-j)) •
      (if j=p then z else (0 : V))) = z := by
  rw [sum_eq_single p]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem mixed (P : A →ₗ[ℚ] V) (w l : A) (z background : V)
    (p h : ℕ) (x B q : ℚ)
    (hp : ∀ j ≤ p, P (w^j * l^(p-j)) =
      (q^j * row h j B) • background + if j=p then z else 0) :
    P ((w + ((-x)*q) • l)^p) = (q^p * normalize p h x B) • background + z := by
  rw [expansion]
  have e : ∀ j ∈ range (p+1), P (w^j * l^(p-j)) =
        (q^j * row h j B) • background + if j=p then z else 0 :=
    fun j hj => hp j (Nat.le_of_lt_succ (mem_range.mp hj))
  unfold normalize
  rw [mul_sum,sum_smul,← only_top p x q z,← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  rw [e j hj,smul_add,smul_smul,combine p h j hj]
  rfl

end DivisorCover
