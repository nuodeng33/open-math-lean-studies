import FirstPoleHorizontalHighMap
import FirstPoleHorizontalEquationsMap

/-! Separate the unit part of the third correction from the two displacement factors. The shift and the mixed term in the sample are retained separately. -/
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

def drift (a : FiberRows K) :=
  (a.g-1)*(a.Δ-a.k^3)+a.g*(a.x-a.F)*(a3 a.V a.W/a.ω)-a.g*a.l*a.b+
    (a.k^2-a.W.coeff 0)*a.J-a.k^2*(a.l/a.ω)*a.F+a.l^2+
    (a.L.coeff 4+a.k*a.F)*(adjustedH a.V a.W/a.ω)

theorem Inputs.third_expansion [CharZero K] :
    ∃ u v : K, A.valuation u≤1 ∧ A.valuation v≤1 ∧
      a.point.t-a.Δ-a.F*a.point.l₆=a.drift+2*a.d*(a.ω*a.l-a.I)+
        (a.z*a.r)^2*(a3 a.V a.W/a.ω)+a.z*u+a.d*a.x*v-a.q*(skew a.V a.W a.P/a.ω) := by
  obtain ⟨u,v,x,y,e⟩ := sample_change c.win
  refine ⟨u,v,x,y,?_⟩
  unfold sample at e
  rw [pure_axis a.T a.P a.O c.win.quart c.win.deg] at e
  have h₀ : zeroBase a.V a.W a.L a.P/a.ω=
      a.k^3+(a.k^2-a.W.coeff 0)*a.J-a.k^2*(a.l/a.ω)*a.F+a.l^2+
      (a.L.coeff 4+a.k*a.F)*(adjustedH a.V a.W/a.ω) := by
    dsimp only [zeroBase,FiberRows.k,FiberRows.l,FiberRows.F,FiberRows.J]
    rw [c.five]
    field_simp [c.win.ne]
  have h : skew a.V a.W a.R/a.ω=
      zeroBase a.V a.W a.L a.P/a.ω+2*a.d*(a.ω*a.l-a.I)+
        (a.z*a.r)^2*(a3 a.V a.W/a.ω)+a.z*u+a.d*a.x*v := by
    rw [←c.sys.scales.2.2.2.2.1]
    dsimp only [FiberRows.R,FiberRows.d,FiberRows.l,FiberRows.I,FiberRows.k]
    rw [c.five] at e
    linear_combination e
  change skew a.V a.W a.R/a.ω+a.g*(a.x*(a3 a.V a.W/a.ω)+b3 a.V a.W)-
    a.q*(skew a.V a.W a.P/a.ω)-a.Δ-a.F*(a.g*(a3 a.V a.W/a.ω))=_
  rw [h,h₀]
  unfold drift Δ b3 FiberRows.k FiberRows.b FiberRows.l
  ring

theorem Inputs.delta_rate [CharZero K] {ρ : K} {r s : ResidueField A}
    (d : reads A (a.d/ρ) r) (q : reads A (a.q/ρ) s) :
    reads A (a.z/ρ) 0 ∧ reads A ((a.g-1)/ρ) 0 := by
  have dz : reads A (a.z/ρ) 0 := by
    have e := (c.sys.scales.2.2.2.1.mul q).mul c.read_d
    exact carry e (by rw [c.sys.scales.1];ring) (by ring)
  have f := gain_formula c.win c.five
  have x : reads A (a.z*a.s/ρ) (r*a.vf A) :=
    carry (d.mul c.read_x) (by rw [c.sys.scales.2.2.2.2.1];ring) rfl
  have y : reads A (a.z*a.s) 0 := ⟨c.win.shift,c.sys.ex⟩
  have b := (dz.mul (reads.of_le (offset_bounded c.win))).add (c.read_l.mul (x.mul y))
  refine ⟨dz,carry b ?_ (by ring)⟩
  unfold g FiberRows.q FiberRows.l
  rw [f]
  ring

theorem Inputs.t_value [CharZero K] :
    reads A a.point.t (a.vD A-2*a.vf A/3) := by
  obtain ⟨u,v,hu,hv,e⟩ := c.third_expansion
  have k := reads.even (i:=2) c.win.good.w (by decide)
  have m := reads.even (i:=0) c.win.good.w (by decide)
  have l := reads.even (i:=4) c.win.good.l (by decide)
  have j := (c.read_g.sub (Point.onev A)).mul (c.read_D.sub (third_read k))
  have x := (c.read_g.mul (c.read_x.sub c.read_f)).mul c.low_a
  have b := (c.read_g.mul c.small_l).mul c.small_b
  have p := ((square_read k).sub m).mul c.read_J
  have q := ((square_read k).mul c.read_l).mul c.read_f
  have y := (l.add (k.mul c.read_f)).mul c.read_h
  have w₀ : reads A a.drift 0 := carry ((((((j.add x).sub b).add p).sub q).add
    (square_read c.small_l)).add y) rfl (by ring)
  have z := reads.of_lt c.win.tiny
  have r := reads.of_lt (c.win.linear.trans_lt c.win.small)
  have i := c.read_d.twice.mul (((reads.of_lt c.win.small).mul c.small_l).sub c.read_I)
  have a₀ := (((((w₀.add i).add ((square_read r).mul c.low_a)).add
    (z.mul (reads.of_le hu))).add ((c.read_d.mul c.read_x).mul (reads.of_le hv))).sub
    ((reads.of_lt c.q).mul c.skew_P))
  have t : reads A (a.point.t-a.Δ-a.F*a.point.l₆) 0 := carry a₀ e (by ring)
  have l₆ : reads A a.point.l₆ (-2/3) := carry (c.read_g.mul c.low_a) rfl (by ring)
  exact carry ((t.add c.read_D).add (c.read_f.mul l₆)) (by ring) (by ring)

#print axioms Inputs.third_expansion
#print axioms Inputs.delta_rate
#print axioms Inputs.t_value
end FiberRows
end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
