import FirstPoleHorizontalMomentMap

/-! Read the first mixed quotient through the next order. The two unshifted low coefficients are kept separately until the high sum has been bounded. -/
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

def correctionB (a : FiberRows K) :=
  a.V.coeff 1/a.ω+slopeB a.k (a.V.coeff 4) (a.b/a.ω) (a.l/a.ω)
def correctionK (a : FiberRows K) :=
  slopeK a.k (a.L.coeff 4) (a.l/a.ω) a.point.j a.point.p (a.L.coeff 1/a.ω)

theorem Inputs.a_expression :
    a.point.a₃-a.Δ= -a.lambdaRatio*a.I+a.F*a.correctionB-a.l^2+
      a.point.k*a.correctionK+a.point.h*(a.L.coeff 4-2*a.F*a.k)+
      (a.point.j+a.point.p)*a.k^2+a.J*(a.M.coeff 5/a.ω) := by
  have h := first_mixed c.win.ne a.V a.W a.L a.P c.five
  dsimp only [point,third,correctionB,correctionK,lambdaRatio,FiberRows.b,FiberRows.l,FiberRows.k,I,F,Δ]
  rw [c.sys.m]
  dsimp only [mainD] at h
  linear_combination h

theorem Inputs.corrections :
    reads A a.correctionB (-2/3) ∧ A.valuation a.correctionK≤1 := by
  have i := reads.even (i:=4) c.win.good.v0 (by decide)
  have k := reads.even (i:=2) c.win.good.w (by decide)
  have b := (((neg_read c.read_b).mul (square_read k)).sub (i.mul c.read_l)).add
    (((Point.num3 A).mul (square_read k)).mul c.read_l)
  have g := reads.even (i:=4) c.win.good.l (by decide)
  have n := reads.odd (i:=1) c.win.ne c.win.good.l (by decide)
  have v := (((square_read k).add (g.mul c.read_l)).add ((c.read_j.add c.read_p).mul k)).sub n
  exact ⟨carry (c.one.add b) rfl (by ring),v.1⟩

theorem Inputs.a_residue (f : a.vf A=0) :
    reads A a.point.a₃ (a.vD A) := by
  obtain ⟨b,h⟩ := c.corrections
  have k := reads.even (i:=2) c.win.good.w (by decide)
  have i := reads.even (i:=4) c.win.good.l (by decide)
  have r := (neg_read c.read_lambda).mul c.read_I
  have u := ((r.add (c.read_f.mul b)).sub (square_read c.small_l)).add (c.read_k.mul (reads.of_le h))
  have w := c.read_h.mul (i.sub (c.read_f.twice.mul k))
  have m := (c.read_j.add c.read_p).mul (square_read k)
  have j := c.read_J.mul (reads.odd (i:=5) c.win.ne c.Mg (by decide))
  have y : reads A (a.point.a₃-a.Δ) 0 := carry (((u.add w).add m).add j)
    c.a_expression (by rw [f];ring)
  exact carry (y.add c.read_D) (by ring) (by ring)

#print axioms Inputs.a_expression
#print axioms Inputs.corrections
#print axioms Inputs.a_residue

variable [CharZero K]
variable [CharZero (ResidueField A)]
variable {ρ : K} {r s : ResidueField A} (d : reads A (a.d/ρ) r) (q : reads A (a.q/ρ) s)
include d q

theorem Inputs.next_a {F : ResidueField A} (e : a.vD A=0) (n : ρ≠0)
    (w : reads A ρ 0) (u : reads A (a.F/ρ) F) :
    reads A ((a.point.a₃-a.Δ)/ρ) (-2*F/3-(3*r+2*s)*a.vI A) := by
  have f := read_eq c.read_f (self_small w n u.1)
  obtain ⟨z,b₀⟩ := c.corrections
  have k := reads.even (i:=2) c.win.good.w (by decide)
  have i := reads.even (i:=4) c.win.good.l (by decide)
  obtain ⟨_,l,h,m,j⟩ := c.lower_rates d q
  have l₀ := (c.high_rates d q).1
  have t := c.sum_rate d q f e
  have a₀ : reads A (a.l/ρ) 0 :=
    carry (l₀.mul (reads.of_lt c.win.small)) (by field_simp [c.win.ne]) (by ring)
  have g := (((neg_read l).mul c.read_I).add (u.mul z)).sub (a₀.mul c.small_l)
  have y := (g.add (h.mul (reads.of_le b₀))).add (j.mul (i.sub (c.read_f.twice.mul k)))
  have v := m.mul (reads.odd (i:=5) c.win.ne c.Mg (by decide))
  apply carry ((y.add (t.mul (square_read k))).add v)
  · rw [c.a_expression]
    unfold FiberRows.k
    ring
  rw [f]
  ring

#print axioms Inputs.next_a
end FiberRows
end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
