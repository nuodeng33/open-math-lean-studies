import FirstPoleHorizontalSlotMap
import FirstPoleHorizontalQuotientMap

/-! Uniform bounds for the two shifted quotient columns and both odd residual corrections. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 6300000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Horizontal

open Linear

namespace FiberRows
variable {A : ValuationSubring K} {a : FiberRows K}

variable (c : a.Inputs A)
include c

theorem Inputs.quotient_bounded {V : K[X]} (h : (parityGrade A.valuation (A.valuation a.ω)).Good V) :
    A.valuation (a.sixth V)≤1 ∧ A.valuation (a.third V)≤1 := by
  have r := reads.odd (i:=3) c.win.ne h (by decide)
  have s := reads.odd (i:=5) c.win.ne h (by decide)
  have t := reads.even (i:=6) h (by decide)
  have q := reads.even (i:=2) c.win.good.w (by decide)
  have l := (r.sub (q.mul s)).sub (c.read_l.mul t)
  refine ⟨(t.sub (c.read_f.mul s)).1,?_⟩
  convert (l.sub (c.read_J.mul s)).1 using 2
  unfold third mixedRow FiberRows.l
  ring

theorem Inputs.read_N [CharZero (ResidueField A)] :
    reads A (a.N.coeff 5/a.ω) (5/3) :=
  fifth_secondary c.win c.sys.n c.b c.l c.h c.five c.one

theorem Inputs.r_values [CharZero K] :
    A.valuation a.point.r≤1 ∧ A.valuation a.point.s≤1 ∧ reads A a.point.y 0 := by
  have u := (c.sys.scales).2.2.2.1
  have q := reads.of_lt c.q
  have r := (displacement_identity c.win c.five c.sys.ex).2.2
  have j := reads.even (i:=2) c.win.good.w (by decide)
  have o := reads.odd (i:=11) c.win.ne c.win.good.o (by decide)
  have k := (((u.mul q).mul o).add ((c.read_x.mul c.read_p).mul j))
  exact ⟨Six.times_bounded A.valuation u.1 r.1,r.2,carry k rfl (by ring)⟩

theorem Inputs.r₆_bound :
    A.valuation a.point.r₆≤1 ∧ A.valuation a.point.r₃≤1 := by
  have q := reads.even (i:=0) c.win.good.w (by decide)
  have k := reads.even (i:=2) c.win.good.w (by decide)
  have x := reads.even (i:=6) c.win.good.v0 (by decide)
  have u := reads.even (i:=4) c.win.good.v0 (by decide)
  exact ⟨(q.sub (square_read k)).1,(((c.read_k.mul (x.sub k)).add u).sub q).1⟩

theorem Inputs.high_B [CharZero K] [CharZero (ResidueField A)] :
    UpperError A a.ω a.V a.W a.point.highB := by
  have h := second_even c.win.ne a.L c.win.oct c.win.quart
  have m : a.point.highB=((3*a.b+2*a.l)/a.ω)*(a.ω*(-5*a.b+2*a.l))/64 := by
    dsimp only [Point.highB,point,sixth,lambdaRatio,F,Δ,k]
    rw [c.sys.n]
    exact h
  rw [m]
  have w := reads.of_lt c.win.small
  have v := w.mul (((neg_read (Point.num5 A)).mul c.small_b).add c.small_l.twice)
  have u : UpperError A a.ω a.V a.W (((3*a.b+2*a.l)/a.ω)*(a.ω*(-5*a.b+2*a.l))) :=
    Controlled.mul c.slot v.1
  exact Controlled.div_nat u 64 (by decide)

theorem Inputs.n_correction [CharZero (ResidueField A)] :
    A.valuation a.point.n₀≤1 ∧ (a.vf A=0 → reads A a.point.n₀ (a.vI A/4)) := by
  have l := c.read_lambda
  have k := reads.even (i:=2) c.win.good.w (by decide)
  have i := reads.even (i:=4) c.win.good.v0 (by decide)
  have q := reads.even (i:=0) c.win.good.w (by decide)
  have e := Point.div_read (c.read_I.add (((square_read k).sub q).mul c.read_f))
    (Point.num4 A) (by norm_num)
  have b := (((neg_read i).add q.twice).add (square_read k))
  have t := (Point.div_read ((((Point.num5 A).mul l).mul b)) (Point.num256 A)
    (by norm_num)).add (Point.div_read (Point.num3 A)
      (show reads A (32:K) 32 from natural 32) (by norm_num))
  have r := e.add ((((square_read (reads.of_lt c.win.small)).mul l)).mul t)
  exact ⟨r.1,fun f=> carry r rfl (by rw [f];ring)⟩

#print axioms Inputs.quotient_bounded
#print axioms Inputs.r_values
#print axioms Inputs.read_N
#print axioms Inputs.high_B
#print axioms Inputs.n_correction
end FiberRows
end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
