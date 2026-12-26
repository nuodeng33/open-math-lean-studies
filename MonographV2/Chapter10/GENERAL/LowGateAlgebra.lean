import FullDegree
open Set Filter Topology Polynomial SignBudget
open SignBudget.Pencil SignBudget.Pencil.Compiler

namespace MF01.General.LowGate
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def q0 (z : RawWeights 2) : ℝ := (show Fin 20 → ℝ from z) 0 * (show Fin 20 → ℝ from z) 4
def q1 (z : RawWeights 2) : ℝ := (show Fin 20 → ℝ from z) 0 * (show Fin 20 → ℝ from z) 5 + (show Fin 20 → ℝ from z) 1 * (show Fin 20 → ℝ from z) 4
def q2 (z : RawWeights 2) : ℝ := (show Fin 20 → ℝ from z) 1 * (show Fin 20 → ℝ from z) 5
def l0 (z : RawWeights 2) : ℝ := (show Fin 20 → ℝ from z) 8 + (show Fin 20 → ℝ from z) 10 * q0 z
def l1 (z : RawWeights 2) : ℝ := (show Fin 20 → ℝ from z) 9 + (show Fin 20 → ℝ from z) 10 * q1 z
def l2 (z : RawWeights 2) : ℝ := (show Fin 20 → ℝ from z) 10 * q2 z
def r0 (z : RawWeights 2) : ℝ := (show Fin 20 → ℝ from z) 12 + (show Fin 20 → ℝ from z) 14 * q0 z
def r1 (z : RawWeights 2) : ℝ := (show Fin 20 → ℝ from z) 13 + (show Fin 20 → ℝ from z) 14 * q1 z
def r2 (z : RawWeights 2) : ℝ := (show Fin 20 → ℝ from z) 14 * q2 z

def out0 (z : RawWeights 2) : ℝ := (show Fin 20 → ℝ from z) 16 + (show Fin 20 → ℝ from z) 18 * q0 z + (show Fin 20 → ℝ from z) 19 * (l0 z * r0 z)
def out1 (z : RawWeights 2) : ℝ := (show Fin 20 → ℝ from z) 17 + (show Fin 20 → ℝ from z) 18 * q1 z + (show Fin 20 → ℝ from z) 19 * (l0 z * r1 z + l1 z * r0 z)
def out2 (z : RawWeights 2) : ℝ := (show Fin 20 → ℝ from z) 18 * q2 z + (show Fin 20 → ℝ from z) 19 * (l0 z * r2 z + l1 z * r1 z + l2 z * r0 z)
def out3 (z : RawWeights 2) : ℝ := (show Fin 20 → ℝ from z) 19 * (l1 z * r2 z + l2 z * r1 z)
def out4 (z : RawWeights 2) : ℝ := (show Fin 20 → ℝ from z) 19 * l2 z * r2 z

theorem rawPoly2_expansion (z : RawWeights 2) :
    rawPoly 2 z =
      C (out0 z) + C (out1 z)*X + C (out2 z)*X^2 +
        C (out3 z)*X^3 + C (out4 z)*X^4 := by
  change (Fin 20 → ℝ) at z
  simp [rawPoly,readout,line,wire,weights,row,slots,width,Finset.sum_range_succ]
  simp [out0,out1,out2,out3,out4,q0,q1,q2,l0,l1,l2,r0,r1,r2,map_add,map_mul]
  ring

theorem rawMap2_coeff (z : RawWeights 2) :
    rawMap 2 (show Fin 20 → ℝ from z) 0 = out0 z ∧ rawMap 2 (show Fin 20 → ℝ from z) 1 = out1 z ∧ rawMap 2 (show Fin 20 → ℝ from z) 2 = out2 z ∧
    rawMap 2 (show Fin 20 → ℝ from z) 3 = out3 z ∧ rawMap 2 (show Fin 20 → ℝ from z) 4 = out4 z := by
  simp [rawMap, rawPoly2_expansion]

end
end MF01.General.LowGate
