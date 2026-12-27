import FirstPoleAxisLength
import FirstPoleAxisProduct

/-! Either normalized variation contradicts the independence of the even labels when the two rescaled corrections are integral. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

open MultiplicationBudget.BReflection.QuarterRank
variable {E : Type} [Field E] [CharZero E]

namespace Tangent

namespace Axis
variable (z : Axis E)

theorem quiet_exclusion (u : z.Quiet) (ind : z.independent)
    (ch : z.d.coeff 2= -2 ∨ z.d.coeff 2=0 ∧ z.h.coeff 2=1) : False := by
  rcases ch with b|⟨b,h⟩
  · obtain ⟨y,sel⟩ := z.pivot_pair b
    let x : Fin 15 → E := ![z.W.coeff 0,z.W.coeff 1,z.h.coeff 2,z.V.coeff 1,z.V.coeff 2,z.V.coeff 3,z.L.coeff 2,y,z.P.coeff 2,
      u.U.coeff 2,u.U.coeff 0,u.n.coeff 0,u.s.coeff 0,u.s.coeff 1,u.s.coeff 2]
    apply z.fifteen ind x
    intro D all
    obtain ⟨v,w,l,t,p4⟩ := sel D (all 0) (all 1) (all 2) (all 4) (all 5)
      (all 6) (fun _ => all 3) (all 7)
    have g := z.over_of_known v w l t (by rw [b];exact D.neg_mem (num2 D)) (all 2)
    obtain ⟨U,c,n⟩ := u.control g (all 9) (all 10) (all 11)
    obtain ⟨p,q⟩ := u.main_pass b g p4 (all 8) U c n
    exact ⟨v,t,p,u.even_mem g U q (all 12) (all 13) (all 14)⟩
  let x : Fin 15 → E := ![z.V.coeff 0,z.V.coeff 1,z.V.coeff 2,z.V.coeff 3,z.W.coeff 0,z.W.coeff 1,z.P.coeff 4,u.q.coeff 0,u.q.coeff 1,
    u.U.coeff 2,u.U.coeff 0,u.n.coeff 0,u.s.coeff 0,u.s.coeff 1,u.s.coeff 2]
  apply z.fifteen ind x
  intro D all
  obtain ⟨v,w,l,t⟩ := z.low_data b h (all 0) (all 1) (all 2) (all 3) (all 4) (all 5)
  have g := z.over_of_known v w l t (by rw [b];exact D.zero_mem)
    (by rw [h];exact D.one_mem)
  obtain ⟨U,c,n⟩ := u.control g (all 9) (all 10) (all 11)
  have q : written D u.q := by
    apply written.capped u.dq
    intro i hi
    interval_cases i
    · exact all 7
    exact all 8
  exact ⟨v,t,u.low_pass b h g (all 6) U c n q,
    u.even_mem g U q (all 12) (all 13) (all 14)⟩

#print axioms quiet_exclusion
end Axis
end Tangent
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
