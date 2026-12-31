import CubicEdge

namespace TriangleReturn

open Finset CubicReturn

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Cube (I : Type*) := I → I → I → ℝ

def gram (t : Cube I) (i j : I) := ∑ k, ∑ l, t i k l * t j k l

def graph (t : Cube I) (i : I) := ∑ j, ∑ k, t i j k * gram t j k

def energy (t : Cube I) := ∑ i, mass (t i)

def diag (c : I → ℝ) (i j : I) := if i=j then c i else 0

def column (c : I → ℝ) (r : Cube I) : Cube (Option I)
  | none, none, none => 1
  | none, some j, some k => diag c j k
  | some i, none, some k => diag c i k
  | some i, some j, none => diag c i j
  | some i, some j, some k => r i j k
  | _, _, _ => 0

omit [DecidableEq I] in
theorem gramMass (t : Cube I) (i : I) : gram t i i = mass (t i) := by
  simp only [gram,mass,pow_two]

theorem diagPair (c : I → ℝ) (i j : I) :
    ∑ k, diag c i k * diag c j k = if i=j then (c i)^2 else 0 := by
  rw [Fintype.sum_eq_single i]
  · by_cases h : i=j
    · subst j
      simp [diag,pow_two]
    · simp [diag, h, Ne.symm h]
  · intro k hk
    simp [diag,hk.symm]

theorem diagVS (c : I → ℝ) (f : I → I → ℝ) :
    ∑ i, ∑ j, diag c i j * f i j = ∑ i, c i * f i i := by
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_eq_single i]
  · simp [diag]
  · intro j hj
    simp [diag,hj.symm]

theorem gramHead (c : I → ℝ) (r : Cube I) :
    gram (column c r) none none = 1+∑ i, c i ^ 2 := by
  simp only [gram, Fintype.sum_option, column, zero_mul, sum_const_zero, mul_one, add_zero,
    zero_add, diagPair, ite_true]

theorem gramHeadRow (c : I → ℝ) (r : Cube I) (i : I) :
    gram (column c r) none (some i) = ∑ j, c j * r i j j := by
  simp only [gram, Fintype.sum_option, column, zero_mul, mul_zero, sum_const_zero,
    add_zero, zero_add, diagVS]

omit [DecidableEq I] in
theorem gramSwap (t : Cube I) (i j : I) : gram t i j = gram t j i := by
  unfold gram
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm ..

theorem gramRowRow (c : I → ℝ) (r : Cube I) (i j : I) :
    gram (column c r) (some i) (some j) =
    2*(if i=j then c i ^ 2 else 0) + gram r i j := by
  simp only [gram,Fintype.sum_option,column,zero_mul,zero_add,sum_add_distrib,diagPair]
  ring

end TriangleReturn
