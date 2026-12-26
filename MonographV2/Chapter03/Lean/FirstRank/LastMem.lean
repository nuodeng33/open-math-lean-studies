import FirstRank.LastPivots
import FirstRank.Cut

namespace MultiplicationBudget.BReflection.FirstRank
open Matrix
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 130000

variable {E : Type} [Field E] [CharZero E]

def lastInputs (z : Point E) : Fin 16 → E := ![z.A, z.K, z.B, z.M, z.C1, z.N, z.C0, z.I, z.p, z.J, z.L, z.t, z.g, z.u2, z.u1, z.u0]

theorem last_mem (T : IntermediateField ℚ E) (z : Point E) (H : Kernel z) (hm : z.m = 0) (hy : z.y = 0) (hf : z.f = 1)
    (hy₀ : ∀ i, lastInputs z i ∈ T) :
    ∀ i, frame z i ∈ T := by
  have vA : z.A ∈ T := hy₀ 0
  have vK : z.K ∈ T := hy₀ 1
  have vB : z.B ∈ T := hy₀ 2
  have vM : z.M ∈ T := hy₀ 3
  have vC1 : z.C1 ∈ T := hy₀ 4
  have vN : z.N ∈ T := hy₀ 5
  have vC0 : z.C0 ∈ T := hy₀ 6
  have vI : z.I ∈ T := hy₀ 7
  have vp : z.p ∈ T := hy₀ 8
  have vJ : z.J ∈ T := hy₀ 9
  have vL : z.L ∈ T := hy₀ 10
  have vt : z.t ∈ T := hy₀ 11
  have vg : z.g ∈ T := hy₀ 12
  have vu2 : z.u2 ∈ T := hy₀ 13
  have vu1 : z.u1 ∈ T := hy₀ 14
  have vu0 : z.u0 ∈ T := hy₀ 15
  have va : z.a ∈ T := by
    rw [last_a z H hm hy hf]
    exact T.zero_mem
  have vq : z.q ∈ T := by
    rw [last_q z H hm hy hf]
    exact (T.add_mem (T.mul_mem (T.neg_mem vA) vp) (T.mul_mem vK vp))
  have vb : z.b ∈ T := by
    rw [last_b z H hm hy hf]
    exact (T.add_mem (T.sub_mem (T.sub_mem (T.mul_mem (pow_mem vA 2) vp) (T.mul_mem (T.mul_mem vA vK) vp)) (T.mul_mem vB vp)) (T.mul_mem vM vp))
  have vr : z.r ∈ T := by
    rw [last_r z H hm hy hf]
    exact (T.add_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.add_mem (T.add_mem (T.add_mem (T.mul_mem (T.mul_mem (T.neg_mem (pow_mem vA 2)) vB) vp) (T.mul_mem (T.mul_mem (T.mul_mem vA vB) vK) vp)) (T.mul_mem (T.mul_mem vA vC1) vp)) (T.mul_mem (pow_mem vB 2) vp)) (T.mul_mem (T.mul_mem vB vM) vp)) (T.mul_mem vC0 vp)) (T.mul_mem (T.mul_mem vC1 vK) vp)) (T.mul_mem vI vp))
  have vs : z.s ∈ T := by
    rw [last_s z H hm hy hf]
    exact (T.add_mem (T.sub_mem (T.sub_mem (T.add_mem (T.add_mem (T.add_mem (T.mul_mem (T.mul_mem (T.neg_mem (pow_mem vA 2)) vC1) vp) (T.mul_mem (T.mul_mem vA vC0) vp)) (T.mul_mem (T.mul_mem (T.mul_mem vA vC1) vK) vp)) (T.mul_mem (T.mul_mem vB vC1) vp)) (T.mul_mem (T.mul_mem vC0 vK) vp)) (T.mul_mem (T.mul_mem vC1 vM) vp)) (T.mul_mem vJ vp))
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

#print axioms last_mem

end
end MultiplicationBudget.BReflection.FirstRank
