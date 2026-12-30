import KSFinalLResolution

namespace KSFinal
noncomputable section
namespace Low
open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget Forms KSClifford KSClifford.System

variable {d : ℚ} {I : Type} {K : I → IntermediateField ℚ ℝ}
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


namespace Block
variable (U : Block d)


def letter (i : V4) := vecQ d (U.x i)
def blade (i : V4) := U.letter i * actual.χ
def pack := ∑ i, (U.w i)⁻¹ • halfWedge (U.blade i)

theorem letter_chi (i : V4) : U.letter i * actual.χ = actual.χ * (U.letter i).transpose := by
  have h := (actual.adjoint (U.letter i)).mp (good_of_projected _ (fixed_vec d _))
  have hh := congrArg (fun x => actual.χ * x * actual.χ) h
  rw [← Matrix.mul_assoc actual.χ actual.dual,actual.inverse,one_mul,
    Matrix.mul_assoc,Matrix.mul_assoc,actual.inverse',mul_one] at hh
  exact hh.symm

theorem skew (i : V4) : (U.blade i).transpose = -U.blade i := by
  rw [blade,Matrix.transpose_mul,actual.skew,neg_mul,← U.letter_chi]

theorem square (i : V4) : U.letter i * U.letter i = U.w i • (1:QMat) := by
  have hh := antiFull (U.letter i) (U.letter i) (fixed_vec _ _) (fixed_vec _ _)
  rw [mul_smul,← two_smul ℚ] at hh
  exact smul_right_injective _ (by norm_num : (2:ℚ) ≠ 0) hh

theorem anti (i j : V4) (h : i≠j) :
    U.letter i * U.letter j = -(U.letter j * U.letter i) :=
  mixed_anti _ _ _ (U.off _ _ h)

def frame : Family ℚ V4 QMat where
  E := U.letter
  ν := U.w
  nz := U.nz
  sq := U.square
  anti := U.anti

theorem sym_pack : symmetric U.pack := by
  rw [symmetric,pack,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,show rev (halfWedge (U.blade i)) = halfWedge (U.blade i) from
    sym_half _ (U.skew i)]

theorem alt_pack : alternating U.pack := by
  intro i j k l
  have ha (a : V4) := alternating_half _ (U.skew a) i j k l
  simp only [pack,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    fun a => (ha a).1,fun a => (ha a).2.1,fun a => (ha a).2.2,
    mul_neg,Finset.sum_neg_distrib,true_and]

end Block

end Low
end
end KSFinal
