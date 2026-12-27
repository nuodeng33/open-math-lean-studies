import FirstPoleHorizontalMomentMap

/-! The mixed displacement correction stays in the two-generator ideal. When the sixth slot tends to zero, its first-order value is independent of the two sample quotients. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 7200000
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

theorem Inputs.drift_rate :
    let k := view A a.ω a.W 2
    let j := view A a.ω a.W 0
    reads A (a.drift/ρ)
      ((k^2-j)*((2*r+10*s/3)*a.vf A)-k^2*(-3*(3*r+2*s)/8)*a.vf A) := by
  intro k j
  have t := (c.delta_rate d q).2
  obtain ⟨x,_,_,m,h⟩ := c.lower_rates d q
  have l := (c.high_rates d q).1
  have w := reads.even (i:=2) c.win.good.w (by decide)
  have i := reads.even (i:=0) c.win.good.w (by decide)
  have v := reads.even (i:=4) c.win.good.l (by decide)
  have l₀ : reads A (a.l/ρ) 0 :=
    carry (l.mul (reads.of_lt c.win.small)) (by field_simp [c.win.ne]) (by ring)
  have h₀ := t.mul (c.read_D.sub (third_read w))
  have x₀ := (c.read_g.mul x).mul c.low_a
  have b₀ := (c.read_g.mul l₀).mul c.small_b
  have m₀ := ((square_read w).sub i).mul m
  have f₀ := ((square_read w).mul l).mul c.read_f
  have p := (v.add (w.mul c.read_f)).mul h
  have e := ((((((h₀.add x₀).sub b₀).add m₀).sub f₀).add (l₀.mul c.small_l)).add p)
  apply carry e
  · dsimp only [drift,FiberRows.k,point]
    ring
  unfold k j
  ring

theorem Inputs.t_error :
    A.valuation ((a.point.t-a.Δ-a.F*a.point.l₆)/ρ)≤1 ∧
    (a.vf A=0 → reads A ((a.point.t-a.Δ-a.F*a.point.l₆)/ρ)
      (-2*r*a.vI A-2*s*a.vI A/3)) := by
  obtain ⟨u,v,hu,hv,i⟩ := c.third_expansion
  have e := c.drift_rate d q
  have t := d.twice.mul (((reads.of_lt c.win.small).mul c.small_l).sub c.read_I)
  have z := (c.delta_rate d q).1
  have j := (d.mul (reads.of_lt c.win.small)).mul (reads.of_lt (c.win.linear.trans_lt c.win.small))
  have m := j.mul c.low_a
  have n := z.mul (reads.of_le hu)
  have p := (d.mul c.read_x).mul (reads.of_le hv)
  have v₀ := ((((e.add t).add m).add n).add p).sub (q.mul c.skew_P)
  have u₀ : a.d*a.ω=a.z*a.r := div_mul_cancel₀ _ c.win.ne
  have f : a.z*a.r/ρ=a.d/ρ*a.ω := by rw [←u₀];ring
  have eq : (a.point.t-a.Δ-a.F*a.point.l₆)/ρ=
      a.drift/ρ+2*(a.d/ρ)*(a.ω*a.l-a.I)+
      (a.d/ρ*a.ω*(a.z*a.r))*(a3 a.V a.W/a.ω)+a.z/ρ*u+
      a.d/ρ*a.x*v-a.q/ρ*(skew a.V a.W a.P/a.ω) := by
    rw [i,←f]
    ring
  exact ⟨(carry v₀ eq rfl).1,fun c₀ => carry v₀ eq (by rw [c₀];ring)⟩

omit d q in
theorem Inputs.rough_t : Controlled A a.d a.q (a.point.t-a.Δ-a.F*a.point.l₆) := by
  obtain ⟨_,nd,nq,_⟩ := c.sys.scales
  rcases le_total (A.valuation a.d) (A.valuation a.q) with k|k
  · have p := (c.t_error (ratio_bounded nq k) (read_unit nq A)).1
    have e := (Controlled.right A a.d a.q).mul p
    rwa [mul_div_cancel₀ _ nq] at e
  have p := (c.t_error (read_unit nd A) (ratio_bounded nd k)).1
  have e := (Controlled.left A a.d a.q).mul p
  rwa [mul_div_cancel₀ _ nd] at e

theorem Inputs.next_t {F : ResidueField A} (n : ρ≠0)
    (m : reads A ρ 0) (u : reads A (a.F/ρ) F) :
    reads A ((a.point.t-a.Δ)/ρ) (-2*F/3-2*r*a.vI A-2*s*a.vI A/3) := by
  have f := read_eq c.read_f (self_small m n u.1)
  have k := (c.t_error d q).2 f
  have v : reads A a.point.l₆ (-2/3) := carry (c.read_g.mul c.low_a) rfl (by ring)
  exact carry (k.add (u.mul v)) (by ring) (by ring)

#print axioms Inputs.drift_rate
#print axioms Inputs.t_error
#print axioms Inputs.rough_t
#print axioms Inputs.next_t
end FiberRows
end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
