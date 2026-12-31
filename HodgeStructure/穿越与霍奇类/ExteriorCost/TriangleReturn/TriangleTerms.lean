import TriangleResidual

namespace TriangleReturn
open Finset CubicReturn

variable {I : Type*} [Fintype I]

def innerVec (u : I → ℝ) (d : I → I → ℝ) := ∑ i, ∑ j, d i j * (u i * u j)

def mixed (u : I → ℝ) (d : I → I → ℝ) (E : Cube I) :=
  ∑ i, ∑ j, ∑ k, u i * (d j k * E i j k)

def innerCube (d : I → I → ℝ) := ∑ i, ∑ j, ∑ k, d i j * (d i k * d j k)

def innerMass (d : I → I → ℝ) (E : Cube I) := ∑ i, ∑ j, d i j * gram E i j

def innerDiag (c : I → ℝ) (d : I → I → ℝ) := ∑ i, c i*d i i

def quadDiag (c : I → ℝ) (d : I → I → ℝ) := ∑ i, d i i*c i^2

theorem graphResid (r : ℝ) (u : I → ℝ) (d : I → I → ℝ) (E : Cube I) :
    graph (resid r u d E) none =
      r*(r^2+4*vMass u+mass d) + 5*innerVec u d + 2*mixed u d E +
       2*innerCube d + innerMass d E := by
  have hmix : ∑ i, u i * gram (resid r u d E) none (some i) =
      r*vMass u+2*innerVec u d+mixed u d E := by
    simp only [mixedRows,vMass,innerVec,mixed,mul_add,sum_add_distrib,mul_sum]
    congr 2
    · exact sum_congr rfl fun _ _ => by ring
    · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hlow : ∑ i, ∑ j, d i j * gram (resid r u d E) (some i) (some j) =
      innerVec u d+2*innerCube d+innerMass d E := by
    simp only [lowRows,innerVec,innerCube,innerMass,mul_add,sum_add_distrib,mul_sum]
    congr 2
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  unfold graph
  simp only [Fintype.sum_option,resid,sum_add_distrib]
  simp_rw [fun j => gramSwap (resid r u d E) (some j) none]
  rw [gramMass,headMass,hmix,hlow]
  ring

variable [DecidableEq I]

theorem graphSecond (a r : ℝ) (c u : I → ℝ) (d : I → I → ℝ) (E : Cube I) :
    graph (column (adjoin (-a) c) (resid r u d E)) (some none) =
      (4*a^2+r^2+4*vMass u+mass d)*r +
        (-2*a*innerDiag c d + 2*quadDiag c d + 5*innerVec u d +
          2*mixed u d E + 2*innerCube d + innerMass d E) := by
  rw [graphRow,graphResid]
  simp only [Fintype.sum_option,adjoin,resid,innerDiag,quadDiag]
  ring

end TriangleReturn
