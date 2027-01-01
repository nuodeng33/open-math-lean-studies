import FixedGapMaps

namespace FixedGap

open Matrix

variable {K : Type*} [Field K] {α β ι : Type*}
  [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α] [DecidableEq β] [DecidableEq ι]

variable {G : Matrix α α K} {H : Matrix β β K} {r : K} (P : Pair G H r)

theorem cross_adj : (left P)ᵀ * G = G * right P ∧ (right P)ᵀ * G = G * left P := by
  unfold left right
  constructor
  · rw [transpose_mul,Matrix.mul_assoc,P.bg,← Matrix.mul_assoc,P.ca,Matrix.mul_assoc]
  · rw [transpose_mul,Matrix.mul_assoc,P.cg,← Matrix.mul_assoc,P.ba,Matrix.mul_assoc]

theorem expansion : diff P = (2*r) • (1 : Matrix α α K) - (left P + right P) := by
  unfold diff left right
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,P.bs,P.cs,two_mul,add_smul]
  abel

end FixedGap
