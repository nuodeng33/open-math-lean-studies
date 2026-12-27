import FirstPoleHorizontalRowMap
import FirstPoleHorizontalSizeMap

/-! All first-order terms entering the third projection at an arbitrary scale bounding both displacements. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 7400000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Horizontal

open Linear

namespace FiberRows
variable [CharZero K] {A : ValuationSubring K} {a : FiberRows K}

variable (c : a.Inputs A)
include c

variable [CharZero (ResidueField A)]
variable {ρ : K} {r s : ResidueField A} (d : reads A (a.d/ρ) r) (q : reads A (a.q/ρ) s)
include d q

theorem Inputs.lower_rates :
    reads A ((a.x-a.F)/ρ) 0 ∧ reads A (a.lambdaRatio/ρ) (3*r+2*s) ∧
    reads A (a.point.k/ρ) ((3*r+2*s)*a.vf A) ∧
    reads A (a.J/ρ) ((2*r+10*s/3)*a.vf A) ∧
    reads A (a.point.h/ρ) 0 := by
  have g := c.sys.equations
  have u := (c.r_values).1
  have z := d.mul c.read_d
  have b := q.mul c.read_d
  obtain ⟨k,l,m,_⟩ := c.entry_corrections
  have t := reads.of_lt c.win.small
  have i := ((neg_read ((square_read t).mul z)).add (b.mul (reads.of_le u))).add
    ((z.mul (square_read c.read_x)).mul (reads.of_le c.r_values.2.1))
  have l₀ := (((Point.num3 A).mul d).add q.twice).add (b.mul (reads.of_le l))
  have k₀ := ((((Point.num3 A).mul d).mul c.read_x).add (q.twice.mul c.read_f)).add
    (b.mul (reads.of_le k))
  have m₀ := ((d.mul (c.read_x.add c.read_f)).add
    (q.mul (((Point.num4 A).mul c.read_f).add c.read_n))).add (b.mul (reads.of_le m))
  have h := ((((Point.num4 A).mul z).mul c.read_x).add
    (q.mul (c.read_j.twice.sub c.read_p))).sub
      (((c.sys.scales.2.2.2.1.mul q).mul c.read_d).mul c.t_value)
  refine ⟨carry i ?_ (by ring),carry l₀ ?_ (by ring),carry k₀ ?_ (by ring),
    carry m₀ ?_ (by ring),carry h ?_ (by ring)⟩
  · change (a.point.x-a.point.f)/ρ=_
    rw [g.tenth]
    dsimp only [point]
    ring
  · change a.point.l/ρ=_
    rw [g.l]
    dsimp only [point]
    ring
  · rw [g.k]
    dsimp only [point]
    ring
  · change a.point.m/ρ=_
    rw [g.m]
    dsimp only [point]
    ring
  rw [g.h]
  dsimp only [point]
  ring

theorem Inputs.high_rates :
    reads A (a.l/a.ω/ρ) (-3*(3*r+2*s)/8) ∧ reads A (a.point.highJ/ρ) 0 := by
  obtain ⟨_,l,_,_,h⟩ := c.lower_rates d q
  have u : reads A (a.point.k*a.lambdaRatio/ρ) 0 :=
    carry (c.read_k.mul l) (by ring) (by ring)
  have v := Controlled.vanish c.slot h u
  have e := Controlled.vanish c.ej h u
  have k := Point.div_read (v.sub ((Point.num3 A).mul l)) (Point.num8 A) (by norm_num)
  refine ⟨carry k ?_ (by ring),e⟩
  unfold lambdaRatio lambdaCol FiberRows.b FiberRows.l
  ring

theorem Inputs.sum_rate (f : a.vf A=0) (e : a.vD A=0) :
    reads A ((a.point.j+a.point.p)/ρ) 0 := by
  obtain ⟨_,l,_,m,_⟩ := c.lower_rates d q
  have h := (c.high_rates d q).2
  have v := c.read_D
  have x := c.read_f
  rw [e] at v
  rw [f] at x m
  have q₀ := Point.div_read ((Point.num3 A).mul v) (Point.num4 A) (by norm_num)
  have t := Point.div_read (x) (Point.num2 A) (by norm_num)
  have p := Point.div_read ((((Point.num5 A).mul (square_read (reads.of_lt c.win.small))).mul
    (square_read c.read_lambda))) (Point.num256 A) (by norm_num)
  have i := (h.add (l.mul ((q₀.add t).add p))).twice.sub m
  apply carry (Point.div_read i (Point.num3 A) (by norm_num))
  · dsimp only [Point.highJ,point,J]
    ring
  ring

#print axioms Inputs.lower_rates
#print axioms Inputs.high_rates
#print axioms Inputs.sum_rate
end FiberRows
end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
