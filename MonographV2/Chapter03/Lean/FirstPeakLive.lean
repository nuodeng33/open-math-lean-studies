import FirstPeakPoleResidual
import FirstPeakAxes

/-! The two scalar identities at an integral quotient, and integrality of the quotient on the tied chart. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000

open IsLocalRing MF25.ReflectionSixthPacket Source

structure Live {K : Type} [Field K] [CharZero K] (w : RowInput K) (p x : K) : Prop where
  H : p=x*(trial (X^32) w p).H
  N : (trial (X^32) w p).N=x*(trial (X^32) w p).J

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {Y : K[X]} {w : RowInput K}
    (h : Model A.valuation Y w) (hc : CenteredAtZero A.valuation)
include h hc

theorem Model.tied_x (ha : w.a=1) (hb : A.valuation w.b=1) : A.valuation w.x≤1 := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let z := shadow A w 0 0 0 0
  have a : z.a=1 := by change red A w.a=1;rw [ha,red_one]
  have b : z.b≠0 := fun e => ((red_vanish h.b).mp e).ne hb
  have m := (h.read_auxiliary hc).2.2
  have n := (Head.main z (red A (entry Y w))).1
  have k := unit_read m (by rw [n,a];exact mul_ne_zero (by norm_num) b)
  have p := h.p11 hc
  rw [(sectionT_ok h.center w).P11,map_mul,k,mul_one] at p
  exact p

theorem Model.live [CharZero (ResidueField A)] (hx : A.valuation w.x≤1) :
    Live (shadow A w 0 0 0 0) (red A (entry Y w)) (red A w.x) := by
  obtain ⟨_,j,f⟩ := h.read_auxiliary hc
  obtain ⟨m,_,_,p⟩ := h.read_columns hc
  have n := ((m 4).mul (reads.of_le (h.p11 hc))).sub (p 7)
  have r := (reads.of_le hx).mul f
  have a := (reads.of_le hx).mul j
  have e : w.x*Constant.J Y w=Constant.N Y w :=
    sub_eq_zero.mp ((Constant.seventh_identity h.center w).symm.trans (congrFun h.solve 0))
  rw [e] at a
  constructor
  · have t : w.x*hOf Y (sectionT Y w)=entry Y w := (sectionT_ok h.center w).P11.symm
    rw [t] at r
    exact r.2
  exact n.2.symm.trans a.2

#print axioms Model.tied_x
#print axioms Model.live
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
