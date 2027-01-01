import FixedGapLocus

namespace FixedGap

open Matrix

variable {K : Type*} [Field K] {α β ι : Type*}
  [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α] [DecidableEq β] [DecidableEq ι]

variable {J : Matrix α ι K} {E : Matrix ι α K} {Z : Matrix α α K} {l : K}

theorem smaller_prod (S : Space J E Z l) {M N : Matrix α α K} {r : K}
    (hn : Z*N=N*Z) (prod : M*N=r • (1 : Matrix α α K)) :
    (E*(M*J))*(E*(N*J)) = r • (1 : Matrix ι ι K) := by
  rw [Matrix.mul_assoc,Matrix.mul_assoc,stays S hn,← Matrix.mul_assoc M,prod,
    Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,S.split]

variable {G : Matrix α α K} {H : Matrix β β K} {r : K} (P : Pair G H r)

theorem smaller_tot (S : Space J E (diff P) l) :
    E*(left P*J)+E*(right P*J) = (2*r-l) • (1 : Matrix ι ι K) := by
  have hu := S.eig
  rw [expansion,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul] at hu
  have eq : (left P+right P)*J = (2*r-l) • J := by
    rw [sub_smul]
    rw [← hu]
    abel
  rw [← Matrix.mul_add,← Matrix.add_mul,eq,Matrix.mul_smul,S.split]

end FixedGap
