module

public import StructureCompetition.Marks45.Chart

/-!
# Strict discriminant and unordered distinct real positions

NIL-SECANT-44-CHECK.md §1. Reciprocal zero is allowed. A double root
has only one position, regardless of the value of a lifted arm.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def plus (z : Chart) := (z.2.2.2.1 + √(discriminant z))/2
def minus (z : Chart) := (z.2.2.2.1 - √(discriminant z))/2

variable {z : Chart} {p q v : ℝ}

theorem position_sum (z : Chart) :
    plus z + minus z = z.2.2.2.1 := by
  unfold plus minus
  ring

theorem position_gap (z : Chart) : plus z - minus z = √(discriminant z) := by
  unfold plus minus
  ring

theorem position_product (hd : 0 ≤ discriminant z) :
    plus z * minus z = z.2.2.2.2 := by
  have he := Real.sq_sqrt hd
  unfold discriminant at he
  unfold plus minus discriminant
  linarith only [he]

theorem position_roots (hd : 0 ≤ discriminant z) :
    root z v ↔ v = plus z ∨ v = minus z := by
  rw [root,← position_product hd,← position_sum z]
  rw [show v^2-(plus z + minus z)*v + plus z * minus z =
    (v-plus z)*(v-minus z) by ring,mul_eq_zero,sub_eq_zero,sub_eq_zero]

theorem position_order (hd : 0 < discriminant z) : minus z < plus z := by
  rw [← sub_pos,position_gap]
  exact Real.sqrt_pos.mpr hd

theorem distinct_roots (hp : root z p) (hq : root z q) (hn : p ≠ q) :
    p+q = z.2.2.2.1 ∧ p*q = z.2.2.2.2 ∧ discriminant z = (p-q)^2 := by
  unfold root at hp hq
  have hs : (p-q)*(p+q-z.2.2.2.1) = 0 := by linear_combination hp-hq
  have h := sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr hn))
  rw [← h] at hp
  have ht : p*q = z.2.2.2.2 := by linarith only [hp]
  exact ⟨h,ht,by rw [discriminant,← h,← ht];ring⟩

theorem real_pair : 0 < discriminant z ↔ ∃ p q, p ≠ q ∧ root z p ∧ root z q := by
  constructor
  · intro hd
    exact ⟨_,_,(position_order hd).ne,(position_roots hd.le).mpr (Or.inr rfl),
      (position_roots hd.le).mpr (Or.inl rfl)⟩
  rintro ⟨p,q,hn,hp,hq⟩
  rw [(distinct_roots hp hq hn).2.2]
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr hn)

end
end StructureCompetition.Marks45
