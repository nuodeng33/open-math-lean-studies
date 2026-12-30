import LedgerDigits
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Lattice.Fold

namespace ParallelTrace
open Finset
noncomputable section

variable {C I : Type*} [Fintype C] [Fintype I]
variable [DecidableEq C]
def topSpot (C : Type*) [Fintype C] := (univ : Finset C).sup position
def off (x y : C) := position x + (topSpot C - position y)

omit [DecidableEq C] in
theorem pos_le (x : C) : position x ≤ topSpot C := le_sup (f:=position) (mem_univ x)

omit [DecidableEq C] in
theorem on_axis (x : C) : off x x = topSpot C := Nat.add_sub_of_le (pos_le x)

omit [DecidableEq C] in
theorem off_unique {x y i j : C} (hne : i ≠ j) :
    off x y = off i j ↔ x = i ∧ y = j := by
  constructor
  · intro h
    have hx := pos_le y
    have hi := pos_le j
    unfold off at h
    have he := separated (x:=x) (y:=y) (z:=i) (w:=j) (by omega)
    exact he.resolve_left (fun hu => hne hu.2)
  · rintro ⟨rfl,rfl⟩
    rfl

omit [DecidableEq C] in
theorem axis_iff (x y : C) : off x y = topSpot C ↔ x = y := by
  constructor
  · intro h
    by_contra he
    exact he ((off_unique he).mp ((on_axis x).trans h.symm)).2
  · rintro rfl
    exact on_axis _

def place (f : I → C) (p : C × I) := off p.1 (f p.2)

theorem oneCell (f : I → C) (v : C × I → ℤ) {x y : C} (h : x ≠ y) :
    coefficient (place f) v (off x y) = ∑ i, if f i = y then v (x,i) else 0 := by
  rw [coefficient,Fintype.sum_prod_type]
  rw [sum_eq_single x]
  · simp [place,off_unique h]
  · intro j _ hj
    simp [place,off_unique h,hj]
  · simp

omit [DecidableEq C] in
theorem onTrace (f : I → C) (v : C × I → ℤ) :
    coefficient (place f) v (topSpot C) = ∑ i, v (f i,i) := by
  classical
  rw [coefficient,Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro i _
  simp [place,axis_iff]

end
end ParallelTrace
