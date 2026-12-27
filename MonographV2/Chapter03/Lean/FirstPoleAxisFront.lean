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

theorem slot_constant (a b : E[X]) :
    (a*b).coeff 0=a.coeff 0*b.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num

theorem t1 :
    z.T.coeff 1=z.L.coeff 1+z.V.coeff 0*z.W.coeff 1+z.V.coeff 1*z.W.coeff 0 := by
  have a := congrArg (fun F : E[X] => F.coeff 1) z.tot
  simp only [coeff_add,
    PairRows.slot1] at a
  linear_combination a

theorem t2 :
    z.T.coeff 2=z.L.coeff 2+z.V.coeff 0+z.V.coeff 1*z.W.coeff 1+z.V.coeff 2*z.W.coeff 0 := by
  have a := congrArg (fun F : E[X] => F.coeff 2) z.tot
  simp only [coeff_add,
    PairRows.slot2,
    z.toFront.w2] at a
  linear_combination a

theorem direction0 :
    z.H.coeff 0=z.h.coeff 0+z.d.coeff 0*z.W.coeff 0+z.V.coeff 0*z.k.coeff 0 := by
  have a := congrArg (fun F : E[X] => F.coeff 0) z.der
  simp only [coeff_add,
    slot_constant] at a
  linear_combination a

theorem jet4 :
    z.T.coeff 2*z.d.coeff 2+z.T.coeff 3*z.d.coeff 1+z.T.coeff 4*z.d.coeff 0+2*(z.H.coeff 0+z.H.coeff 1*z.V.coeff 3+z.H.coeff 2*z.V.coeff 2+z.H.coeff 3*z.V.coeff 1+z.H.coeff 4*z.V.coeff 0)=0 := by
  have a := coeff_eq_zero_above z.smallM (by decide : 2 < 4)
  unfold M at a
  simp only [coeff_add,
    PairRows.slot4,
    coeff_ofNat_mul,
    z.nt0,
    coeff_eq_zero_above z.dd (by decide : 2 < 3),
    coeff_eq_zero_above z.dd (by decide : 2 < 4),
    z.toFront.v4,
    coeff_eq_zero_above z.smallJ (by decide : 2 < 4)] at a
  linear_combination a

theorem jet3 :
    z.T.coeff 1*z.d.coeff 2+z.T.coeff 2*z.d.coeff 1+z.T.coeff 3*z.d.coeff 0+2*(z.H.coeff 0*z.V.coeff 3+z.H.coeff 1*z.V.coeff 2+z.H.coeff 2*z.V.coeff 1+z.H.coeff 3*z.V.coeff 0)=0 := by
  have a := coeff_eq_zero_above z.smallM (by decide : 2 < 3)
  unfold M at a
  simp only [coeff_add,
    PairRows.slot3,
    coeff_ofNat_mul,
    z.nt0,
    coeff_eq_zero_above z.dd (by decide : 2 < 3),
    coeff_eq_zero_above z.smallJ (by decide : 2 < 3)] at a
  linear_combination a

theorem jet2 :
    z.T.coeff 1*z.d.coeff 1+z.T.coeff 2*z.d.coeff 0+2*(z.H.coeff 0*z.V.coeff 2+z.H.coeff 1*z.V.coeff 1+z.H.coeff 2*z.V.coeff 0)+z.J.coeff 2=z.M.coeff 2 := by
  have a := (rfl : z.M.coeff 2=z.M.coeff 2)
  change (z.T*z.d+2*(z.H*z.V)+z.J).coeff 2=z.M.coeff 2 at a
  simp only [coeff_add,
    PairRows.slot2,
    coeff_ofNat_mul,
    z.nt0] at a
  linear_combination a

theorem jet1 :
    z.T.coeff 1*z.d.coeff 0+2*(z.H.coeff 0*z.V.coeff 1+z.H.coeff 1*z.V.coeff 0)+z.J.coeff 1=z.M.coeff 1 := by
  have a := (rfl : z.M.coeff 1=z.M.coeff 1)
  change (z.T*z.d+2*(z.H*z.V)+z.J).coeff 1=z.M.coeff 1 at a
  simp only [coeff_add,
    PairRows.slot1,
    coeff_ofNat_mul,
    z.nt0] at a
  linear_combination a

theorem jet0 :
    2*(z.H.coeff 0*z.V.coeff 0)+z.J.coeff 0=z.M.coeff 0 := by
  have a := (rfl : z.M.coeff 0=z.M.coeff 0)
  change (z.T*z.d+2*(z.H*z.V)+z.J).coeff 0=z.M.coeff 0 at a
  simp only [coeff_add,
    slot_constant,
    coeff_ofNat_mul,
    z.nt0] at a
  linear_combination a

#print axioms jet4
#print axioms jet1
#print axioms t2
end Axis
end Tangent
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
