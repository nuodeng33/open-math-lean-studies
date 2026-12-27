import FirstPoleHorizontalFrameMap

/-! The third and fifth divided odd coefficients retain the original translation. Read the constant quotient and its sixth slot. -/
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

theorem Inputs.small_l : reads A a.l 0 := self_small (reads.of_lt c.win.small) c.win.ne c.read_l.1
theorem Inputs.small_b : reads A a.b 0 := self_small (reads.of_lt c.win.small) c.win.ne c.read_b.1
theorem Inputs.small_p : reads A (a.P.coeff 11) 0 :=
  self_small (reads.of_lt c.win.small) c.win.ne c.read_p.1
theorem Inputs.read_J : reads A a.J 0 := carry (c.read_j.sub c.read_p) rfl (by ring)

theorem Inputs.read_three : reads A (a.V.coeff 3/a.ω) 0 := by
  have e := c.h
  unfold directionH at e
  rw [c.b,c.l] at e
  have p := reads.odd (i:=3) c.win.ne c.win.good.v0 (by decide)
  exact carry p rfl (by linear_combination -e)

theorem Inputs.low_a : reads A (a3 a.V a.W/a.ω) (-2/3) := by
  have k := reads.even (i:=2) c.win.good.w (by decide)
  have b := reads.even (i:=6) c.win.good.v0 (by decide)
  have u := reads.even (i:=4) c.win.good.v0 (by decide)
  have x := c.read_three
  have e := ((c.one.sub (b.mul x)).sub (k.mul (x.sub (b.mul c.read_b)))).sub
    (c.read_l.mul (u.sub (square_read b)))
  exact carry e (adjusted_three _ _ _) (by ring)

theorem Inputs.skew_P : reads A (skew a.V a.W a.P/a.ω) (2*a.vI A/3) := by
  have p := reads.odd (i:=3) c.win.ne c.win.good.p (by decide)
  have q := reads.odd (i:=5) c.win.ne c.win.good.p (by decide)
  have r := reads.even (i:=6) c.win.good.p (by decide)
  have s := reads.even (i:=8) c.win.good.p (by decide)
  have k := reads.even (i:=2) c.win.good.w (by decide)
  have m := reads.even (i:=6) c.win.good.v0 (by decide)
  have u := (p.sub (k.mul q)).sub (c.read_l.mul r)
  have v := (c.read_three.sub (k.mul c.read_b)).sub (c.read_l.mul m)
  apply carry (u.sub (s.mul v))
  · rw [skew_eq]
    unfold mixedRow FiberRows.b FiberRows.l
    ring
  linear_combination -c.low

theorem Inputs.constant_slots :
    reads A (a.D.coeff 6) (a.vU A) ∧
    reads A (a.D.coeff 3/a.ω) (view A a.ω a.P 3) ∧
    reads A (a.D.coeff 5/a.ω) (view A a.ω a.P 5) := by
  have v := reads.even (i:=6) c.win.good.v0 (by decide)
  have r := reads.even (i:=8) c.win.good.p (by decide)
  have p := r.sub (c.small_p.mul c.small_b)
  have d := (reads.even (i:=6) c.win.good.p (by decide)).sub
    ((c.small_p.mul (reads.of_le (c.win.good.v0 3).1)).add (p.mul v))
  have x := (reads.odd (i:=3) c.win.ne c.win.good.p (by decide)).sub
    ((c.read_p.mul (reads.even (i:=0) c.win.good.v0 (by decide))).add (p.mul c.read_three))
  have y := (reads.odd (i:=5) c.win.ne c.win.good.p (by decide)).sub
    ((c.read_p.mul (reads.even (i:=2) c.win.good.v0 (by decide))).add (p.mul c.read_b))
  have f : view A a.ω a.V 6=2*view A a.ω a.W 2 := sub_eq_zero.mp c.k
  refine ⟨carry d ?_ (by unfold vU interceptU;rw [f];ring),
    carry x ?_ (by ring),carry y ?_ (by ring)⟩
  · rw [c.constant,coeff_sub,residual_product _ _ 6 (by decide)]; rfl
  · rw [c.constant,coeff_sub,residual_product _ _ 3 (by decide)]
    dsimp only [point,FiberRows.b]
    ring
  rw [c.constant,coeff_sub,residual_product _ _ 5 (by decide)]
  dsimp only [point,FiberRows.b]
  ring

theorem Inputs.quotient_values (f : a.vf A=0) :
    reads A a.point.c₆ (a.vU A) ∧ reads A a.point.c₃ (2*a.vI A/3) ∧
    reads A a.point.a₆ (-a.vI A) := by
  obtain ⟨v,x,y⟩ := c.constant_slots
  have k := reads.even (i:=2) c.win.good.w (by decide)
  have z := c.read_f
  rw [f] at z
  have d₆ := v.sub (z.mul y)
  have d₃ := ((x.sub (k.mul y)).sub (c.read_l.mul v)).sub (c.read_J.mul y)
  have v₆ := reads.even (i:=6) c.win.good.v0 (by decide)
  have v₄ := reads.even (i:=4) c.win.good.v0 (by decide)
  have m := (c.read_I.add (((v₆.mul k).sub v₄).mul z)).sub
    (c.small_l.mul (reads.of_le (c.win.good.l 5).1))
  have g := m.sub (z.mul (reads.odd (i:=5) c.win.ne c.Mg (by decide)))
  refine ⟨carry d₆ rfl (by ring),carry d₃ ?_ (by linear_combination -c.low),
    carry (neg_read g) ?_ (by ring)⟩
  · dsimp only [point,third,mixedRow,FiberRows.l]
    ring
  dsimp only [point,sixth,I,FiberRows.k,FiberRows.l,F]
  rw [c.sys.m,(first_slots a.V a.W a.L a.P).1]

#print axioms Inputs.low_a
#print axioms Inputs.skew_P
#print axioms Inputs.constant_slots
#print axioms Inputs.quotient_values
end FiberRows
end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
