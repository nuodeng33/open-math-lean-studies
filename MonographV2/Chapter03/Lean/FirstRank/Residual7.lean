import FirstRank.Sliced
import FirstRank.Forms

namespace MultiplicationBudget.BReflection.FirstRank
open Matrix
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 130000

theorem residual7 {E : Type} [Field E] [CharZero E] (z : Point E) (u : E)
    (H : Kernel z) (hm : z.m = 1) (S : Sliced z u) :
    eval z.A z.K u P7 = 0 := by
  have he := H.r7
  rw [row7,hm,S.eqB,S.eqC1,S.eqC0,S.eqM,S.eqN,S.eqI,S.eqJ,S.eqL,S.eqa,S.eqp,S.eqy,S.eqf,slice_h z H hm,slice_j z u H hm S,slice_w z u H hm S,slice_x z u H hm S,slice_q z u H hm S,slice_b z u H hm S] at he
  norm_num [P7,eval,mono]
  linear_combination 2*he

#print axioms residual7

end
end MultiplicationBudget.BReflection.FirstRank
