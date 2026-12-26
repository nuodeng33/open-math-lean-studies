import FirstRank.MiddlePivots
import FirstRank.Cut

namespace MultiplicationBudget.BReflection.FirstRank
open Matrix
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 130000

variable {E : Type} [Field E] [CharZero E]

def middleInputs (z : Point E) : Fin 16 → E := ![z.A, z.K, z.B, z.M, z.C1, z.C0, z.I, z.a, z.J, z.L, z.b, z.g, z.u2, z.u1, z.u0, z.f]

theorem middle_mem (T : IntermediateField ℚ E) (z : Point E) (H : Kernel z) (hm : z.m = 0) (hy : z.y = 1)
    (hy₀ : ∀ i, middleInputs z i ∈ T) :
    ∀ i, frame z i ∈ T := by
  have vA : z.A ∈ T := hy₀ 0
  have vK : z.K ∈ T := hy₀ 1
  have vB : z.B ∈ T := hy₀ 2
  have vM : z.M ∈ T := hy₀ 3
  have vC1 : z.C1 ∈ T := hy₀ 4
  have vC0 : z.C0 ∈ T := hy₀ 5
  have vI : z.I ∈ T := hy₀ 6
  have va : z.a ∈ T := hy₀ 7
  have vJ : z.J ∈ T := hy₀ 8
  have vL : z.L ∈ T := hy₀ 9
  have vb : z.b ∈ T := hy₀ 10
  have vg : z.g ∈ T := hy₀ 11
  have vu2 : z.u2 ∈ T := hy₀ 12
  have vu1 : z.u1 ∈ T := hy₀ 13
  have vu0 : z.u0 ∈ T := hy₀ 14
  have vf : z.f ∈ T := hy₀ 15
  have vN : z.N ∈ T := by
    rw [middle_N z H hm hy]
    exact (T.add_mem (T.add_mem (T.add_mem (T.sub_mem (T.sub_mem (pow_mem vA 3) (T.mul_mem (pow_mem vA 2) vK)) (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) vB)) (T.mul_mem vA vM)) (T.mul_mem vB vK)) vC1)
  have vp : z.p ∈ T := by
    rw [middle_p z H hm hy]
    exact (T.add_mem (T.sub_mem (T.sub_mem (T.add_mem (T.add_mem (T.add_mem (T.add_mem (T.sub_mem (T.add_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) (pow_mem vA 2)) vB) (T.mul_mem (pow_mem vA 2) va)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) vB) vK)) (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) vC1)) (T.mul_mem (T.mul_mem vA vK) va)) (T.mul_mem (T.natCast_mem 2) (pow_mem vB 2))) (T.mul_mem (T.mul_mem (T.natCast_mem 2) vB) vM)) (T.mul_mem vB va)) (T.mul_mem (T.natCast_mem 2) vC0)) (T.mul_mem (T.mul_mem (T.natCast_mem 2) vC1) vK)) (T.mul_mem (T.natCast_mem 2) vI)) (T.mul_mem vM va)) (T.mul_mem va vf))
  have vq : z.q ∈ T := by
    rw [middle_q z H hm hy]
    exact (T.sub_mem (T.add_mem (T.sub_mem (T.add_mem (T.add_mem (T.sub_mem (T.sub_mem (T.add_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.add_mem (T.add_mem (T.add_mem (T.mul_mem (T.mul_mem (T.neg_mem (T.natCast_mem 2)) (pow_mem vA 3)) va) (T.mul_mem (T.mul_mem (T.natCast_mem 2) (pow_mem vA 2)) vC1)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 3) (pow_mem vA 2)) vK) va)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) vB) va)) (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) vC0)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) vC1) vK)) (T.mul_mem (T.mul_mem vA (pow_mem vK 2)) va)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) vM) va)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) va) vf)) (T.mul_mem (T.mul_mem (T.natCast_mem 2) vB) vC1)) (T.mul_mem (T.mul_mem vB vK) va)) (T.mul_mem (T.mul_mem (T.natCast_mem 2) vC0) vK)) (T.mul_mem (T.mul_mem (T.natCast_mem 2) vC1) vM)) (T.mul_mem (T.natCast_mem 2) vJ)) (T.mul_mem (T.mul_mem vK vM) va)) (T.mul_mem (T.mul_mem vK va) vf))
  have vo : z.o ∈ T := by
    rw [middle_o z H hm hy]
    exact (T.add_mem (T.sub_mem (T.add_mem (T.sub_mem (T.add_mem (T.sub_mem (T.add_mem (T.add_mem (T.add_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.add_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.add_mem (T.add_mem (T.sub_mem (T.add_mem (T.sub_mem (T.add_mem (T.sub_mem (T.sub_mem (T.add_mem (T.add_mem (T.sub_mem (T.add_mem (T.add_mem (T.add_mem (T.sub_mem (T.sub_mem (T.add_mem (T.sub_mem (T.sub_mem (T.add_mem (T.add_mem (T.add_mem (T.sub_mem (T.add_mem (T.sub_mem (T.add_mem (T.sub_mem (T.add_mem (T.add_mem (T.add_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) (pow_mem vA 4)) vB) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 4) (pow_mem vA 3)) vB) vK)) (T.mul_mem (T.mul_mem (T.natCast_mem 2) (pow_mem vA 3)) vC1)) (T.mul_mem (T.mul_mem (pow_mem vA 3) vK) va)) (T.mul_mem (T.mul_mem (T.natCast_mem 4) (pow_mem vA 2)) (pow_mem vB 2))) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) (pow_mem vA 2)) vB) (pow_mem vK 2))) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 4) (pow_mem vA 2)) vB) vM)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) (pow_mem vA 2)) vB) va)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) (pow_mem vA 2)) vB) vf)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 4) (pow_mem vA 2)) vC1) vK)) (T.mul_mem (T.mul_mem (T.natCast_mem 2) (pow_mem vA 2)) vI)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) (pow_mem vA 2)) (pow_mem vK 2)) va)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) (pow_mem vA 2)) vM) va)) (T.mul_mem (T.mul_mem (pow_mem vA 2) va) vf)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 4) vA) (pow_mem vB 2)) vK)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) vB) vC1)) (T.mul_mem (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 4) vA) vB) vK) vM)) (T.mul_mem (T.mul_mem (T.mul_mem vA vB) vK) va)) (T.mul_mem (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) vB) vK) vf)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) vC1) (pow_mem vK 2))) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) vC1) vM)) (T.mul_mem (T.mul_mem vA vC1) va)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) vC1) vf)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) vI) vK)) (T.mul_mem (T.mul_mem vA (pow_mem vK 3)) va)) (T.mul_mem (T.mul_mem (T.mul_mem vA vK) vM) va)) (T.mul_mem (T.natCast_mem 2) (pow_mem vB 3))) (T.mul_mem (T.mul_mem (T.natCast_mem 4) (pow_mem vB 2)) vM)) (T.mul_mem (T.mul_mem (T.natCast_mem 2) (pow_mem vB 2)) va)) (T.mul_mem (T.mul_mem (T.natCast_mem 2) (pow_mem vB 2)) vf)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vB) vC1) vK)) (T.mul_mem (T.mul_mem (T.natCast_mem 2) vB) vI)) (T.mul_mem (T.mul_mem vB (pow_mem vK 2)) va)) (T.mul_mem (T.mul_mem (T.natCast_mem 2) vB) (pow_mem vM 2))) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 4) vB) vM) va)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vB) vM) vf)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 4) vB) va) vf)) (T.mul_mem vC0 va)) (T.mul_mem (T.mul_mem (T.natCast_mem 2) vC0) vf)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vC1) vK) vM)) (T.mul_mem (T.mul_mem vC1 vK) va)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vC1) vK) vf)) (T.mul_mem (T.mul_mem (T.natCast_mem 2) vI) vM)) (T.mul_mem vI va)) (T.mul_mem (T.mul_mem (T.natCast_mem 2) vI) vf)) (T.mul_mem (T.mul_mem (pow_mem vK 2) vM) va)) (T.mul_mem (T.mul_mem (pow_mem vK 2) va) vf)) (T.mul_mem (T.natCast_mem 2) vL)) (T.mul_mem (T.mul_mem (T.natCast_mem 2) (pow_mem vM 2)) va)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 3) vM) va) vf)) (T.mul_mem va (pow_mem vf 2))) vb)
  have vr : z.r ∈ T := by
    rw [middle_r z H hm hy]
    exact (T.sub_mem (T.add_mem (T.sub_mem (T.add_mem (T.add_mem (T.add_mem (T.add_mem (T.add_mem (T.add_mem (T.sub_mem (T.add_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.add_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.add_mem (T.sub_mem (T.add_mem (T.sub_mem (T.sub_mem (T.add_mem (T.sub_mem (T.add_mem (T.sub_mem (T.sub_mem (T.add_mem (T.sub_mem (T.add_mem (T.sub_mem (T.add_mem (T.add_mem (T.add_mem (T.sub_mem (T.add_mem (T.add_mem (T.add_mem (T.add_mem (T.add_mem (T.add_mem (T.add_mem (T.sub_mem (T.add_mem (T.sub_mem (T.sub_mem (T.mul_mem (T.mul_mem (T.neg_mem (T.natCast_mem 2)) (pow_mem vA 3)) vJ) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) (pow_mem vA 2)) vB) vI)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) (pow_mem vA 2)) vC0) vM)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) (pow_mem vA 2)) vC0) va)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) (pow_mem vA 2)) vC1) vN)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) (pow_mem vA 2)) vJ) vK)) (T.mul_mem (pow_mem vA 2) vb)) (T.mul_mem (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) vB) vC1) va)) (T.mul_mem (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) vB) vI) vK)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 4) vA) vB) vJ)) (T.mul_mem (T.mul_mem vA vB) vq)) (T.mul_mem (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) vC0) vK) vM)) (T.mul_mem (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) vC0) vK) va)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) vC0) vN)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) vC1) vI)) (T.mul_mem (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) vC1) vK) vN)) (T.mul_mem (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) vC1) va) vf)) (T.mul_mem (T.mul_mem vA vC1) vp)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) vJ) vM)) (T.mul_mem (T.mul_mem vA vJ) va)) (T.mul_mem (T.mul_mem vA vK) vb)) (T.mul_mem (T.mul_mem vA vf) vq)) (T.mul_mem (T.mul_mem (T.natCast_mem 2) (pow_mem vB 2)) vI)) (T.mul_mem (T.mul_mem (pow_mem vB 2) va) vf)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vB) vC0) vM)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vB) vC0) va)) (T.mul_mem (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vB) vC1) vK) va)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vB) vC1) vN)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vB) vI) vM)) (T.mul_mem (T.mul_mem vB vI) va)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vB) vJ) vK)) (T.mul_mem (T.mul_mem vB vK) vq)) (T.mul_mem vB vb)) (T.mul_mem (T.mul_mem vB vf) vp)) (T.mul_mem (T.mul_mem (T.natCast_mem 2) vC0) vI)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vC0) vK) vN)) (T.mul_mem (T.mul_mem (T.natCast_mem 2) vC0) (pow_mem vM 2))) (T.mul_mem (T.mul_mem vC0 vM) va)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vC0) va) vf)) (T.mul_mem vC0 vp)) (T.mul_mem (pow_mem vC1 2) va)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vC1) vI) vK)) (T.mul_mem (T.mul_mem (T.natCast_mem 2) vC1) vJ)) (T.mul_mem (T.mul_mem vC1 vK) vp)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vC1) vM) vN)) (T.mul_mem (T.mul_mem vC1 vN) va)) (T.mul_mem vC1 vq)) (T.mul_mem (T.natCast_mem 2) (pow_mem vI 2))) (T.mul_mem (T.mul_mem (T.natCast_mem 2) vI) vp)) (T.mul_mem (T.mul_mem (T.natCast_mem 4) vJ) vN)) (T.mul_mem (T.mul_mem (T.natCast_mem 2) vL) vM)) (T.mul_mem vL va)) (T.mul_mem (T.mul_mem (T.natCast_mem 2) vM) vb)) (T.mul_mem vM vo)) (T.mul_mem (T.mul_mem (T.natCast_mem 2) vN) vq)) (T.mul_mem vb vf))
  have vs : z.s ∈ T := by
    rw [middle_s z H hm hy]
    exact (T.sub_mem (T.add_mem (T.add_mem (T.sub_mem (T.add_mem (T.add_mem (T.add_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.add_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.add_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.add_mem (T.sub_mem (T.sub_mem (T.add_mem (T.add_mem (T.sub_mem (T.add_mem (T.add_mem (T.sub_mem (T.add_mem (T.sub_mem (T.add_mem (T.add_mem (T.add_mem (T.add_mem (T.add_mem (T.sub_mem (T.add_mem (T.add_mem (T.add_mem (T.add_mem (T.add_mem (T.add_mem (T.add_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.mul_mem (T.mul_mem (T.neg_mem (T.natCast_mem 2)) (pow_mem vA 3)) vL) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) (pow_mem vA 2)) vB) vJ)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) (pow_mem vA 2)) vC0) vN)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) (pow_mem vA 2)) vC1) vI)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) (pow_mem vA 2)) vK) vL)) (T.mul_mem (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) vB) vC0) va)) (T.mul_mem (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) vB) vJ) vK)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 4) vA) vB) vL)) (T.mul_mem (T.mul_mem vA vB) vb)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) vC0) vI)) (T.mul_mem (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) vC0) vK) vN)) (T.mul_mem (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) vC0) va) vf)) (T.mul_mem (T.mul_mem vA vC0) vp)) (T.mul_mem (T.mul_mem vA (pow_mem vC1 2)) va)) (T.mul_mem (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) vC1) vI) vK)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) vC1) vJ)) (T.mul_mem (T.mul_mem vA vC1) vq)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) vL) vM)) (T.mul_mem (T.mul_mem vA vL) va)) (T.mul_mem (T.mul_mem vA vb) vf)) (T.mul_mem vA vr)) (T.mul_mem (T.mul_mem (T.natCast_mem 2) (pow_mem vB 2)) vJ)) (T.mul_mem (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vB) vC0) vK) va)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vB) vC0) vN)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vB) vC1) vI)) (T.mul_mem (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vB) vC1) va) vf)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vB) vJ) vM)) (T.mul_mem (T.mul_mem vB vJ) va)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vB) vK) vL)) (T.mul_mem (T.mul_mem vB vK) vb)) (T.mul_mem (T.mul_mem vB vf) vq)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vC0) vC1) va)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vC0) vI) vK)) (T.mul_mem (T.mul_mem (T.natCast_mem 2) vC0) vJ)) (T.mul_mem (T.mul_mem vC0 vK) vp)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vC0) vM) vN)) (T.mul_mem (T.mul_mem vC0 vN) va)) (T.mul_mem vC0 vq)) (T.mul_mem (T.mul_mem (pow_mem vC1 2) vK) va)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vC1) vI) vM)) (T.mul_mem (T.mul_mem vC1 vI) va)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vC1) vJ) vK)) (T.mul_mem (T.mul_mem vC1 vK) vq)) (T.mul_mem (T.mul_mem (T.natCast_mem 2) vC1) vL)) (T.mul_mem vC1 vb)) (T.mul_mem (T.mul_mem vC1 vf) vp)) (T.mul_mem (T.mul_mem (T.natCast_mem 4) vI) vJ)) (T.mul_mem (T.mul_mem (T.natCast_mem 2) vI) vq)) (T.mul_mem (T.mul_mem (T.natCast_mem 2) vJ) vp)) (T.mul_mem vK vr)) (T.mul_mem (T.mul_mem (T.natCast_mem 4) vL) vN)) (T.mul_mem (T.mul_mem (T.natCast_mem 2) vN) vb)) (T.mul_mem vN vo))
  have vt : z.t ∈ T := by
    rw [middle_t z H hm hy]
    exact (T.sub_mem (T.add_mem (T.sub_mem (T.add_mem (T.add_mem (T.sub_mem (T.add_mem (T.add_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.add_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.add_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.add_mem (T.sub_mem (T.add_mem (T.sub_mem (T.add_mem (T.add_mem (T.add_mem (T.add_mem (T.add_mem (T.add_mem (T.add_mem (T.add_mem (T.add_mem (T.add_mem (T.add_mem (T.sub_mem (T.sub_mem (T.mul_mem (T.mul_mem (T.mul_mem (T.neg_mem (T.natCast_mem 2)) (pow_mem vA 2)) vB) vL) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) (pow_mem vA 2)) vC0) vI)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) (pow_mem vA 2)) vC1) vJ)) (T.mul_mem (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) vB) vK) vL)) (T.mul_mem (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) vC0) vC1) va)) (T.mul_mem (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) vC0) vI) vK)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) vC0) vJ)) (T.mul_mem (T.mul_mem vA vC0) vq)) (T.mul_mem (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) vC1) vJ) vK)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vA) vC1) vL)) (T.mul_mem (T.mul_mem vA vC1) vb)) (T.mul_mem vA vs)) (T.mul_mem (T.mul_mem (T.natCast_mem 2) (pow_mem vB 2)) vL)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vB) vC0) vI)) (T.mul_mem (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vB) vC0) va) vf)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vB) vC1) vJ)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vB) vL) vM)) (T.mul_mem (T.mul_mem vB vL) va)) (T.mul_mem (T.mul_mem vB vb) vf)) (T.mul_mem (pow_mem vC0 2) va)) (T.mul_mem (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vC0) vC1) vK) va)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vC0) vI) vM)) (T.mul_mem (T.mul_mem vC0 vI) va)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vC0) vJ) vK)) (T.mul_mem (T.mul_mem vC0 vK) vq)) (T.mul_mem (T.mul_mem (T.natCast_mem 2) vC0) vL)) (T.mul_mem vC0 vb)) (T.mul_mem (T.mul_mem vC0 vf) vp)) (T.mul_mem (T.mul_mem (pow_mem vC1 2) va) vf)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vC1) vJ) vM)) (T.mul_mem (T.mul_mem vC1 vJ) va)) (T.mul_mem (T.mul_mem (T.mul_mem (T.natCast_mem 2) vC1) vK) vL)) (T.mul_mem (T.mul_mem vC1 vK) vb)) (T.mul_mem (T.mul_mem vC1 vf) vq)) (T.mul_mem (T.mul_mem (T.natCast_mem 4) vI) vL)) (T.mul_mem (T.mul_mem (T.natCast_mem 2) vI) vb)) (T.mul_mem vI vo)) (T.mul_mem (T.natCast_mem 2) (pow_mem vJ 2))) (T.mul_mem (T.mul_mem (T.natCast_mem 2) vJ) vq)) (T.mul_mem vK vs)) (T.mul_mem (T.mul_mem (T.natCast_mem 2) vL) vp)) (T.mul_mem vf vr))
  intro i
  fin_cases i
  · exact vC0
  · exact vB
  · exact vL
  · exact vI
  · exact vM
  · exact va
  · exact vb
  · exact vp
  · exact vt
  · exact vr
  · exact vg
  · exact vu0
  · exact vu2
  · exact T.zero_mem
  · exact T.zero_mem
  · exact T.zero_mem
  · exact T.zero_mem
  · exact T.zero_mem
  · exact T.zero_mem
  · exact T.zero_mem
  · exact T.zero_mem
  · exact vA
  · exact vC1
  · exact vK
  · exact vN
  · exact vJ
  · exact vq
  · exact vs
  · exact vu1
  · exact T.zero_mem
  · exact T.zero_mem

#print axioms middle_mem

end
end MultiplicationBudget.BReflection.FirstRank
