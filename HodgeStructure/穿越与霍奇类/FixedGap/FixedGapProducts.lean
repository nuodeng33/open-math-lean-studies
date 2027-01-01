import FixedGapPair

namespace FixedGap

open Matrix

variable {K : Type*} [Field K] {α β ι : Type*}
  [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α] [DecidableEq β] [DecidableEq ι]

variable {G : Matrix α α K} {H : Matrix β β K} {r : K} (P : Pair G H r)

theorem cross_prod : left P * right P = r^2 • (1 : Matrix α α K) ∧
    right P * left P = r^2 • (1 : Matrix α α K) := by
  unfold left right
  constructor
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc P.C,P.ct,Matrix.smul_mul,
      Matrix.one_mul,Matrix.mul_smul,P.bs,smul_smul,pow_two]
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc P.B,P.bt,Matrix.smul_mul,
      Matrix.one_mul,Matrix.mul_smul,P.cs,smul_smul,pow_two]

theorem stable_pair : diff P * left P = left P * diff P ∧
    diff P * right P = right P * diff P := by
  rw [expansion]
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,(cross_prod P).1,(cross_prod P).2]
  exact ⟨trivial,trivial⟩

end FixedGap
