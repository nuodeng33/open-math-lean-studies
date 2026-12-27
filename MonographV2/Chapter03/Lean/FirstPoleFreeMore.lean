import FirstPoleFreeGaps

/-! Exact readout of the remaining three odd slots in the upper product. The seventh coefficient is allowed to be nonzero. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4300000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]


open MultiplicationBudget.BReflection.QuarterRank Tangent
variable {E : Type} [Field E]
namespace SplitJet
variable (z : SplitJet E)

theorem jet1 :
    z.T.coeff 1*z.d.coeff 0+2*(z.H.coeff 0*z.V.coeff 1+z.H.coeff 1*z.V.coeff 0)+z.J.coeff 1=z.M.coeff 1 := by
  have a := (rfl : z.M.coeff 1=z.M.coeff 1)
  change (z.T*z.d+2*(z.H*z.V)+z.J).coeff 1=z.M.coeff 1 at a
  simp only [coeff_add,
    PairRows.slot1,
    coeff_ofNat_mul,
    z.nt0] at a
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

variable [CharZero E]

theorem two_read :
    z.M.coeff 2=z.d.coeff 2*z.P.coeff 4/2 := by
  have r := z.balance8
  rw [z.toFront.odd4,z.toFront.first_odd] at r
  linear_combination -r

theorem one_read :
    z.M.coeff 1=z.d.coeff 2*(z.P.coeff 3-z.W.coeff 1*z.P.coeff 4)/2 := by
  have r := z.balance7
  rw [z.toFront.even5,z.toFront.odd3,z.toFront.odd4,z.toFront.second_odd,
    z.toFront.first_odd,z.two_read] at r
  linear_combination -r

theorem horizontal_low (b : z.d.coeff 2=0) (g : z.h.coeff 2=1) :
    z.h.coeff 0=z.W.coeff 0 ∧ z.J.coeff 2=2*z.L.coeff 2/3 ∧
      z.J.coeff 1=2*z.L.coeff 1/3 := by
  refine ⟨?_,?_,?_⟩
  · rw [z.m_slot,b,g];ring
  · have a := z.jet2
    rw [z.t1,z.t2,z.direction0,z.toFront.odd1,z.toFront.odd2,z.n_slot,z.m_slot,
      z.toFront.third_odd,z.toFront.second_odd,z.toFront.first_odd,z.two_read,b,g] at a
    linear_combination a
  have a := z.jet1
  rw [z.t1,z.direction0,z.toFront.odd1,z.n_slot,z.m_slot,z.toFront.third_odd,
    z.toFront.second_odd,z.toFront.first_odd,z.one_read,b,g] at a
  linear_combination a

theorem vertical_low (b : z.d.coeff 2= -2) (k : z.V.coeff 3=2*z.W.coeff 1)
    (f : z.L.coeff 3=0) (d : z.D₀=0) :
    let M := z.W.coeff 0
    let p := z.W.coeff 1
    let I := z.L.coeff 2
    let g := z.h.coeff 2
    let a := I+z.V.coeff 0
    z.J.coeff 2=2*I*g/3+2*p*z.L₀-2*M*a-z.P.coeff 4 ∧
    z.J.coeff 1=2*z.L.coeff 1*g/3+2*(z.V.coeff 2-M-p^2)*z.L₀-2*M*p*a-
      z.P.coeff 3+p*z.P.coeff 4 := by
  intro M p I g a
  have d1 : z.V.coeff 1=z.V.coeff 2*z.W.coeff 1-z.W.coeff 1^3 := by
    unfold D₀ at d
    linear_combination d
  have e : z.V.coeff 0= -z.L.coeff 2-z.V.coeff 1*z.W.coeff 1-z.V.coeff 2*z.W.coeff 0 := by
    linear_combination z.nt2-z.t2
  dsimp only [M,p,I,g,a,L₀]
  rw [e,d1]
  constructor
  · have r := z.jet2
    rw [z.t1,z.t2,z.direction0,z.toFront.odd1,z.toFront.odd2,z.n_slot,z.m_slot,
      z.toFront.third_odd,z.toFront.second_odd,z.toFront.first_odd,z.two_read] at r
    unfold Front.G₀ Front.intercept at r
    rw [b,k,f,e,d1] at r
    linear_combination r
  have r := z.jet1
  rw [z.t1,z.direction0,z.toFront.odd1,z.n_slot,z.m_slot,z.toFront.third_odd,
    z.toFront.second_odd,z.toFront.first_odd,z.one_read] at r
  unfold Front.G₀ Front.intercept at r
  rw [b,k,f,e,d1] at r
  linear_combination r

#print axioms two_read
#print axioms one_read
#print axioms horizontal_low
#print axioms vertical_low
end SplitJet
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
