import FixedGapProducts

namespace FixedGap

open Matrix

variable {K : Type*} [Field K] {α β ι : Type*}
  [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α] [DecidableEq β] [DecidableEq ι]

structure Space (J : Matrix α ι K) (E : Matrix ι α K)
    (Z : Matrix α α K) (l : K) : Prop where
  eig : Z*J = l • J
  split : E*J = 1
  full : ∀ R : Matrix α ι K, Z*R = l • R → J * (E*R) = R

variable {J : Matrix α ι K} {E : Matrix ι α K} {Z : Matrix α α K} {l : K}

omit [DecidableEq α] in
theorem stays (S : Space J E Z l) {M : Matrix α α K} (hm : Z * M = M * Z) :
    J*(E*(M*J)) = M*J := by
  apply S.full
  rw [← Matrix.mul_assoc,hm,Matrix.mul_assoc,S.eig,Matrix.mul_smul]

omit [DecidableEq α] in
theorem smaller_adj (S : Space J E Z l) {G M N : Matrix α α K}
    (hm : Z*M=M*Z) (hn : Z*N=N*Z) (ad : Mᵀ*G=G*N) :
    (E*(M*J))ᵀ*(Jᵀ*G*J) = (Jᵀ*G*J)*(E*(N*J)) := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← transpose_mul,stays S hm,transpose_mul,
    Matrix.mul_assoc _ Mᵀ,ad,Matrix.mul_assoc _ J,stays S hn]
  simp only [Matrix.mul_assoc]

end FixedGap
