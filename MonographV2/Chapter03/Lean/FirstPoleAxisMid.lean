import FirstPoleAxisChart

/-! Triangular equations for the chart with a pole in the constant term. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

open MultiplicationBudget.BReflection.QuarterRank
variable {E : Type} [Field E]

namespace Tangent

namespace Axis
variable (z : Axis E)

theorem balance8 :
    0=z.H.coeff 4*z.P.coeff 4+z.M.coeff 2 := by
  have a := congrArg (fun F : E[X] => F.coeff 8) z.identity
  simp only [coeff_add,
    PairRows.slot8,
    coeff_zero,
    coeff_eq_zero_above z.db (by decide : 5 < 8),
    coeff_eq_zero_above z.da (by decide : 4 < 5),
    coeff_eq_zero_above z.da (by decide : 4 < 6),
    coeff_eq_zero_above z.da (by decide : 4 < 7),
    coeff_eq_zero_above z.da (by decide : 4 < 8),
    coeff_eq_zero_above z.smallP (by decide : 4 < 5),
    coeff_eq_zero_above z.smallP (by decide : 4 < 6),
    coeff_eq_zero_above z.smallP (by decide : 4 < 7),
    coeff_eq_zero_above z.smallP (by decide : 4 < 8),
    z.nt0,
    z.toFront.t6,
    coeff_eq_zero_above z.dt.le (by decide : 6 < 7),
    coeff_eq_zero_above z.dt.le (by decide : 6 < 8),
    coeff_eq_zero_above z.smallM (by decide : 2 < 3),
    coeff_eq_zero_above z.smallM (by decide : 2 < 4),
    coeff_eq_zero_above z.smallM (by decide : 2 < 5),
    coeff_eq_zero_above z.smallM (by decide : 2 < 6),
    coeff_eq_zero_above z.smallM (by decide : 2 < 7),
    coeff_eq_zero_above z.smallM (by decide : 2 < 8)] at a
  linear_combination a

theorem balance7 :
    0=z.H.coeff 3*z.P.coeff 4+z.H.coeff 4*z.P.coeff 3+z.T.coeff 5*z.M.coeff 2+z.M.coeff 1 := by
  have a := congrArg (fun F : E[X] => F.coeff 7) z.identity
  simp only [coeff_add,
    PairRows.slot7,
    coeff_zero,
    coeff_eq_zero_above z.db (by decide : 5 < 7),
    coeff_eq_zero_above z.da (by decide : 4 < 5),
    coeff_eq_zero_above z.da (by decide : 4 < 6),
    coeff_eq_zero_above z.da (by decide : 4 < 7),
    coeff_eq_zero_above z.smallP (by decide : 4 < 5),
    coeff_eq_zero_above z.smallP (by decide : 4 < 6),
    coeff_eq_zero_above z.smallP (by decide : 4 < 7),
    z.nt0,
    z.toFront.t6,
    coeff_eq_zero_above z.dt.le (by decide : 6 < 7),
    coeff_eq_zero_above z.smallM (by decide : 2 < 3),
    coeff_eq_zero_above z.smallM (by decide : 2 < 4),
    coeff_eq_zero_above z.smallM (by decide : 2 < 5),
    coeff_eq_zero_above z.smallM (by decide : 2 < 6),
    coeff_eq_zero_above z.smallM (by decide : 2 < 7)] at a
  linear_combination a

theorem balance6 :
    0=z.H.coeff 2*z.P.coeff 4+z.H.coeff 3*z.P.coeff 3+z.H.coeff 4*z.P.coeff 2+z.T.coeff 4*z.M.coeff 2+z.T.coeff 5*z.M.coeff 1+z.M.coeff 0 := by
  have a := congrArg (fun F : E[X] => F.coeff 6) z.identity
  simp only [coeff_add,
    PairRows.slot6,
    coeff_zero,
    coeff_eq_zero_above z.db (by decide : 5 < 6),
    coeff_eq_zero_above z.da (by decide : 4 < 5),
    coeff_eq_zero_above z.da (by decide : 4 < 6),
    coeff_eq_zero_above z.smallP (by decide : 4 < 5),
    coeff_eq_zero_above z.smallP (by decide : 4 < 6),
    z.nt0,
    z.toFront.t6,
    coeff_eq_zero_above z.smallM (by decide : 2 < 3),
    coeff_eq_zero_above z.smallM (by decide : 2 < 4),
    coeff_eq_zero_above z.smallM (by decide : 2 < 5),
    coeff_eq_zero_above z.smallM (by decide : 2 < 6)] at a
  linear_combination a

theorem balance5 :
    0=z.B.coeff 5+z.H.coeff 1*z.P.coeff 4+z.H.coeff 2*z.P.coeff 3+z.H.coeff 3*z.P.coeff 2+z.H.coeff 4*z.P.coeff 1+z.T.coeff 3*z.M.coeff 2+z.T.coeff 4*z.M.coeff 1+z.T.coeff 5*z.M.coeff 0 := by
  have a := congrArg (fun F : E[X] => F.coeff 5) z.identity
  simp only [coeff_add,
    PairRows.slot5,
    coeff_zero,
    coeff_eq_zero_above z.da (by decide : 4 < 5),
    coeff_eq_zero_above z.smallP (by decide : 4 < 5),
    z.nt0,
    coeff_eq_zero_above z.smallM (by decide : 2 < 3),
    coeff_eq_zero_above z.smallM (by decide : 2 < 4),
    coeff_eq_zero_above z.smallM (by decide : 2 < 5)] at a
  linear_combination a

theorem balance4 :
    0=z.B.coeff 4+z.H.coeff 0*z.P.coeff 4+z.H.coeff 1*z.P.coeff 3+z.H.coeff 2*z.P.coeff 2+z.H.coeff 3*z.P.coeff 1+z.H.coeff 4*z.P.coeff 0+z.T.coeff 2*z.M.coeff 2+z.T.coeff 3*z.M.coeff 1+z.T.coeff 4*z.M.coeff 0 := by
  have a := congrArg (fun F : E[X] => F.coeff 4) z.identity
  simp only [coeff_add,
    PairRows.slot4,
    coeff_zero,
    z.nt0,
    coeff_eq_zero_above z.smallM (by decide : 2 < 3),
    coeff_eq_zero_above z.smallM (by decide : 2 < 4)] at a
  linear_combination a

theorem balance3 :
    0=z.B.coeff 3+z.H.coeff 0*z.P.coeff 3+z.H.coeff 1*z.P.coeff 2+z.H.coeff 2*z.P.coeff 1+z.H.coeff 3*z.P.coeff 0+z.T.coeff 1*z.M.coeff 2+z.T.coeff 2*z.M.coeff 1+z.T.coeff 3*z.M.coeff 0 := by
  have a := congrArg (fun F : E[X] => F.coeff 3) z.identity
  simp only [coeff_add,
    PairRows.slot3,
    coeff_zero,
    z.nt0,
    coeff_eq_zero_above z.smallM (by decide : 2 < 3)] at a
  linear_combination a

theorem balance2 :
    0=z.B.coeff 2+z.H.coeff 0*z.P.coeff 2+z.H.coeff 1*z.P.coeff 1+z.H.coeff 2*z.P.coeff 0+z.T.coeff 1*z.M.coeff 1+z.T.coeff 2*z.M.coeff 0 := by
  have a := congrArg (fun F : E[X] => F.coeff 2) z.identity
  simp only [coeff_add,
    PairRows.slot2,
    coeff_zero,
    z.nt0] at a
  linear_combination a

#print axioms balance8
#print axioms balance6
#print axioms balance2
end Axis
end Tangent
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
