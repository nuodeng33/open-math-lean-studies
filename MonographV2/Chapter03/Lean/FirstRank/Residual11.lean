import FirstRank.Sliced
import FirstRank.Forms

namespace MultiplicationBudget.BReflection.FirstRank
open Matrix
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 130000

theorem residual11 {E : Type} [Field E] [CharZero E] (z : Point E) (u : E)
    (H : Kernel z) (hm : z.m = 1) (S : Sliced z u) :
    eval z.A z.K u P11 = 0 := by
  have he := H.r3
  rw [row3,hm,S.eqB,S.eqC1,S.eqC0,S.eqN,S.eqI,S.eqJ,S.eqL,S.eqa,S.eqp,S.eqy,S.eqf,S.eqo,slice_h z H hm,slice_j z u H hm S,slice_w z u H hm S,slice_x z u H hm S,slice_q z u H hm S,slice_b z u H hm S,slice_r z u H hm S,slice_s z u H hm S,slice_t z u H hm S] at he
  norm_num [P11,eval,mono]
  linear_combination 8*he

#print axioms residual11

end
end MultiplicationBudget.BReflection.FirstRank
