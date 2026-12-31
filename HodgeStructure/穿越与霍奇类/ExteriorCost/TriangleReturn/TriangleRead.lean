import TriangleArray

namespace TriangleReturn
open Finset CubicReturn

variable {I : Type*} [Fintype I] [DecidableEq I]

def vMass (c : I → ℝ) := ∑ i, c i ^ 2

def cubic (c : I → ℝ) := ∑ i, c i ^ 3

def rowMass (c : I → ℝ) (r : Cube I) := ∑ i, c i * mass (r i)

theorem normColumn (c : I → ℝ) (r : Cube I) :
    energy (column c r) = 1+3*vMass c+energy r := by
  unfold energy vMass
  simp_rw [← gramMass]
  rw [Fintype.sum_option]
  simp only [gramHead,gramRowRow,ite_true,sum_add_distrib,←mul_sum]
  ring

theorem graphHead (c : I → ℝ) (r : Cube I) :
    graph (column c r) none =
      1+vMass c+2*cubic c+rowMass c r := by
  unfold graph
  simp only [Fintype.sum_option,column,zero_mul,one_mul,sum_const_zero,add_zero,zero_add]
  rw [diagVS,gramHead]
  simp_rw [gramRowRow,gramMass]
  simp only [ite_true,mul_add,sum_add_distrib]
  unfold vMass cubic rowMass
  simp only [mul_sum]
  rw [← add_assoc]
  congr 2
  exact sum_congr rfl fun _ _ => by ring

theorem weightedRow (c : I → ℝ) (r : Cube I) (i : I) :
    (∑ j, ∑ k, r i j k * (2 * (if j=k then c j^2 else 0) + gram r j k)) =
    2*(∑ j, r i j j * c j^2) + graph r i := by
  simp only [mul_add,sum_add_distrib,graph]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_eq_single j]
  · rw [ite_eq_left rfl];ring
  · intro k hk
    simp [hk.symm]

theorem graphRow (c : I → ℝ) (r : Cube I) (i : I) :
    graph (column c r) (some i) =
      2*c i*(∑ j, c j * r i j j)+2*(∑ j, r i j j * c j^2)+graph r i := by
  unfold graph
  simp only [Fintype.sum_option,column,zero_mul,zero_add,sum_add_distrib]
  simp_rw [gramHeadRow,gramRowRow,fun j => gramSwap (column c r) (some j) none,
    gramHeadRow]
  rw [weightedRow]
  unfold diag
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  unfold graph
  ring

end TriangleReturn
