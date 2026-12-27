import FirstPoleTangentFront

/-! The four high equations come from ordinary multiplication.
Use only the degree bounds and the three leading coefficients. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4300000
set_option maxRecDepth 20000

open MultiplicationBudget.BReflection.QuarterRank
variable {E : Type} [Field E]

namespace Tangent.Front
variable (z : Front E)

theorem even5 :
    z.T.coeff 5=z.V.coeff 3+z.W.coeff 1 := by
  have a := congrArg (fun F : E[X] => F.coeff 5) z.tot
  simp only [coeff_add,
    PairRows.slot5,
    coeff_eq_zero_above z.dl (by decide : 3 < 5),
    coeff_eq_zero_above z.dv.le (by decide : 4 < 5),
    coeff_eq_zero_above z.dw.le (by decide : 2 < 3),
    coeff_eq_zero_above z.dw.le (by decide : 2 < 4),
    coeff_eq_zero_above z.dw.le (by decide : 2 < 5),
    z.v4,
    z.w2] at a
  linear_combination a

theorem even4 :
    z.T.coeff 4=z.V.coeff 2+z.V.coeff 3*z.W.coeff 1+z.W.coeff 0 := by
  have a := congrArg (fun F : E[X] => F.coeff 4) z.tot
  simp only [coeff_add,
    PairRows.slot4,
    coeff_eq_zero_above z.dl (by decide : 3 < 4),
    coeff_eq_zero_above z.dw.le (by decide : 2 < 3),
    coeff_eq_zero_above z.dw.le (by decide : 2 < 4),
    z.v4,
    z.w2] at a
  linear_combination a

theorem even3 :
    z.T.coeff 3=z.L.coeff 3+z.V.coeff 1+z.V.coeff 2*z.W.coeff 1+z.V.coeff 3*z.W.coeff 0 := by
  have a := congrArg (fun F : E[X] => F.coeff 3) z.tot
  simp only [coeff_add,
    PairRows.slot3,
    coeff_eq_zero_above z.dw.le (by decide : 2 < 3),
    z.w2] at a
  linear_combination a

theorem odd4 :
    z.H.coeff 4=z.d.coeff 2+z.k.coeff 0 := by
  have a := congrArg (fun F : E[X] => F.coeff 4) z.der
  simp only [coeff_add,
    PairRows.slot4,
    coeff_eq_zero_above z.dh (by decide : 2 < 4),
    coeff_eq_zero_above z.dd (by decide : 2 < 3),
    coeff_eq_zero_above z.dd (by decide : 2 < 4),
    coeff_eq_zero_above z.dw.le (by decide : 2 < 3),
    coeff_eq_zero_above z.dw.le (by decide : 2 < 4),
    coeff_eq_zero_above z.dk (by decide : 0 < 1),
    coeff_eq_zero_above z.dk (by decide : 0 < 2),
    coeff_eq_zero_above z.dk (by decide : 0 < 3),
    coeff_eq_zero_above z.dk (by decide : 0 < 4),
    z.v4,
    z.w2] at a
  linear_combination a

theorem odd3 :
    z.H.coeff 3=z.d.coeff 1+z.d.coeff 2*z.W.coeff 1+z.V.coeff 3*z.k.coeff 0 := by
  have a := congrArg (fun F : E[X] => F.coeff 3) z.der
  simp only [coeff_add,
    PairRows.slot3,
    coeff_eq_zero_above z.dh (by decide : 2 < 3),
    coeff_eq_zero_above z.dd (by decide : 2 < 3),
    coeff_eq_zero_above z.dw.le (by decide : 2 < 3),
    coeff_eq_zero_above z.dk (by decide : 0 < 1),
    coeff_eq_zero_above z.dk (by decide : 0 < 2),
    coeff_eq_zero_above z.dk (by decide : 0 < 3),
    z.w2] at a
  linear_combination a

theorem odd2 :
    z.H.coeff 2=z.h.coeff 2+z.d.coeff 0+z.d.coeff 1*z.W.coeff 1+z.d.coeff 2*z.W.coeff 0+z.V.coeff 2*z.k.coeff 0 := by
  have a := congrArg (fun F : E[X] => F.coeff 2) z.der
  simp only [coeff_add,
    PairRows.slot2,
    coeff_eq_zero_above z.dk (by decide : 0 < 1),
    coeff_eq_zero_above z.dk (by decide : 0 < 2),
    z.w2] at a
  linear_combination a

theorem odd1 :
    z.H.coeff 1=z.h.coeff 1+z.d.coeff 0*z.W.coeff 1+z.d.coeff 1*z.W.coeff 0+z.V.coeff 1*z.k.coeff 0 := by
  have a := congrArg (fun F : E[X] => F.coeff 1) z.der
  simp only [coeff_add,
    PairRows.slot1,
    coeff_eq_zero_above z.dk (by decide : 0 < 1)] at a
  linear_combination a

theorem row8 :
    z.d.coeff 2+2*z.H.coeff 4=0 := by
  have a := coeff_eq_zero_above z.high (by decide : 3 < 8)
  simp only [coeff_add,
    PairRows.slot8,
    coeff_ofNat_mul,
    coeff_eq_zero_above z.dt.le (by decide : 6 < 7),
    coeff_eq_zero_above z.dt.le (by decide : 6 < 8),
    coeff_eq_zero_above z.dd (by decide : 2 < 3),
    coeff_eq_zero_above z.dd (by decide : 2 < 4),
    coeff_eq_zero_above z.dd (by decide : 2 < 5),
    coeff_eq_zero_above z.dd (by decide : 2 < 6),
    coeff_eq_zero_above z.dd (by decide : 2 < 7),
    coeff_eq_zero_above z.dd (by decide : 2 < 8),
    coeff_eq_zero_above z.da (by decide : 4 < 5),
    coeff_eq_zero_above z.da (by decide : 4 < 6),
    coeff_eq_zero_above z.da (by decide : 4 < 7),
    coeff_eq_zero_above z.da (by decide : 4 < 8),
    coeff_eq_zero_above z.dv.le (by decide : 4 < 5),
    coeff_eq_zero_above z.dv.le (by decide : 4 < 6),
    coeff_eq_zero_above z.dv.le (by decide : 4 < 7),
    coeff_eq_zero_above z.dv.le (by decide : 4 < 8),
    coeff_eq_zero_above z.dj (by decide : 5 < 8),
    z.t6,
    z.v4] at a
  linear_combination a

theorem row7 :
    z.d.coeff 1+z.T.coeff 5*z.d.coeff 2+2*(z.H.coeff 3+z.H.coeff 4*z.V.coeff 3)=0 := by
  have a := coeff_eq_zero_above z.high (by decide : 3 < 7)
  simp only [coeff_add,
    PairRows.slot7,
    coeff_ofNat_mul,
    coeff_eq_zero_above z.dt.le (by decide : 6 < 7),
    coeff_eq_zero_above z.dd (by decide : 2 < 3),
    coeff_eq_zero_above z.dd (by decide : 2 < 4),
    coeff_eq_zero_above z.dd (by decide : 2 < 5),
    coeff_eq_zero_above z.dd (by decide : 2 < 6),
    coeff_eq_zero_above z.dd (by decide : 2 < 7),
    coeff_eq_zero_above z.da (by decide : 4 < 5),
    coeff_eq_zero_above z.da (by decide : 4 < 6),
    coeff_eq_zero_above z.da (by decide : 4 < 7),
    coeff_eq_zero_above z.dv.le (by decide : 4 < 5),
    coeff_eq_zero_above z.dv.le (by decide : 4 < 6),
    coeff_eq_zero_above z.dv.le (by decide : 4 < 7),
    coeff_eq_zero_above z.dj (by decide : 5 < 7),
    z.t6,
    z.v4] at a
  linear_combination a

theorem row6 :
    z.d.coeff 0+z.T.coeff 5*z.d.coeff 1+z.T.coeff 4*z.d.coeff 2+2*(z.H.coeff 2+z.H.coeff 3*z.V.coeff 3+z.H.coeff 4*z.V.coeff 2)=0 := by
  have a := coeff_eq_zero_above z.high (by decide : 3 < 6)
  simp only [coeff_add,
    PairRows.slot6,
    coeff_ofNat_mul,
    coeff_eq_zero_above z.dd (by decide : 2 < 3),
    coeff_eq_zero_above z.dd (by decide : 2 < 4),
    coeff_eq_zero_above z.dd (by decide : 2 < 5),
    coeff_eq_zero_above z.dd (by decide : 2 < 6),
    coeff_eq_zero_above z.da (by decide : 4 < 5),
    coeff_eq_zero_above z.da (by decide : 4 < 6),
    coeff_eq_zero_above z.dv.le (by decide : 4 < 5),
    coeff_eq_zero_above z.dv.le (by decide : 4 < 6),
    coeff_eq_zero_above z.dj (by decide : 5 < 6),
    z.t6,
    z.v4] at a
  linear_combination a

theorem row5 :
    z.T.coeff 5*z.d.coeff 0+z.T.coeff 4*z.d.coeff 1+z.T.coeff 3*z.d.coeff 2+2*(z.H.coeff 1+z.H.coeff 2*z.V.coeff 3+z.H.coeff 3*z.V.coeff 2+z.H.coeff 4*z.V.coeff 1)+z.J.coeff 5=0 := by
  have a := coeff_eq_zero_above z.high (by decide : 3 < 5)
  simp only [coeff_add,
    PairRows.slot5,
    coeff_ofNat_mul,
    coeff_eq_zero_above z.dd (by decide : 2 < 3),
    coeff_eq_zero_above z.dd (by decide : 2 < 4),
    coeff_eq_zero_above z.dd (by decide : 2 < 5),
    coeff_eq_zero_above z.da (by decide : 4 < 5),
    coeff_eq_zero_above z.dv.le (by decide : 4 < 5),
    z.v4] at a
  linear_combination a

#print axioms even3
#print axioms odd2
#print axioms row5
#print axioms row8
end Tangent.Front
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
