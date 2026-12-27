import FirstPoleHorizontalFrame

/-! Divide the low equations by any common scale. The product relation makes the adjusted cubic quadratic in the two displacements before any comparison involving the sixth entry. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Horizontal

open Linear
namespace Point

theorem num2 (A : ValuationSubring K) : reads A (2:K) 2 := natural 2
theorem num3 (A : ValuationSubring K) : reads A (3:K) 3 := natural 3
theorem num4 (A : ValuationSubring K) : reads A (4:K) 4 := natural 4
theorem num5 (A : ValuationSubring K) : reads A (5:K) 5 := natural 5
theorem num6 (A : ValuationSubring K) : reads A (6:K) 6 := natural 6
theorem num8 (A : ValuationSubring K) : reads A (8:K) 8 := natural 8
theorem num15 (A : ValuationSubring K) : reads A (15:K) 15 := natural 15
theorem num24 (A : ValuationSubring K) : reads A (24:K) 24 := natural 24
theorem num64 (A : ValuationSubring K) : reads A (64:K) 64 := natural 64
theorem num256 (A : ValuationSubring K) : reads A (256:K) 256 := natural 256

section
variable {A : ValuationSubring K} {x y : K} {a b : ResidueField A}
theorem compare_read (u : reads A x a) (v : reads A y b) (e : x=y) : a=b := by
  rw [e] at u
  exact read_eq u v

theorem vanish_of_product (u : reads A (x*y) 0) (v : reads A y b) (n : b≠0) :
    reads A x 0 := by simpa only [zero_div] using remove u v n

theorem away (u : reads A x a) (p : a≠0) (v : reads A y b) :
    reads A (y/x) (b/a) := div_value (proper u p) v u p

theorem div_read (u : reads A x a) (v : reads A y b) (p : b≠0) :
    reads A (x/y) (a/b) := away v p u

theorem zerov (A : ValuationSubring K) : reads A (0:K) 0 :=
  ⟨(map_zero _).le.trans zero_le,red_zero _⟩

theorem onev (A : ValuationSubring K) : reads A (1:K) 1 := ⟨(map_one _).le,red_one _⟩

theorem vanishes {x y z : K} (vx : reads A x a) (vy : reads A y b)
    (e : z=x-y) (p : a=b) : reads A z 0 := carry (vx.sub vy) e (sub_eq_zero.mpr p).symm

#print axioms div_read
#print axioms vanish_of_product
end

section
variable {w : Point K} {A : ValuationSubring K}
variable [CharZero (ResidueField A)]
variable {f D L U : ResidueField A} {ρ : K}
variable (g : w.Equations) (s : w.Limits A f D L U)
variable {d q : ResidueField A}
variable (a : reads A (w.d/ρ) d) (b : reads A (w.q/ρ) q)

include g s a b

theorem linear_values :
    reads A (w.l/ρ) (3*d+2*q) ∧
    reads A (w.k/ρ) ((3*d+2*q)*f) ∧
    reads A (w.m/ρ) ((2*d+10*q/3)*f) := by
  have z := b.mul s.d
  have l := (((num3 A).mul a).add b.twice).add (z.mul (reads.of_le s.l₀))
  have k := ((((num3 A).mul a).mul s.x).add (b.twice.mul s.f₀)).add (z.mul (reads.of_le s.k₀))
  have m := ((a.mul (s.x.add s.f₀)).add (b.mul (((num4 A).mul s.f₀).add s.n))).add
    (z.mul (reads.of_le s.m₀))
  exact ⟨carry l (by rw [g.l];ring) (by ring),carry k (by rw [g.k];ring) (by ring),
    carry m (by rw [g.m];ring) (by ring)⟩

theorem cubic_order :
    A.valuation (w.h/ρ^2)≤1 ∧ reads A (w.h/ρ) 0 := by
  obtain ⟨_,_,m⟩ := linear_values g s a b
  have r := (s.n.add (s.d.mul s.y)).sub s.t
  have h := ((((num6 A).mul (square_read a)).mul s.x).add
    (((s.a.mul b).mul a).mul r)).add (b.twice.mul m)
  have t := ((((num4 A).mul a).mul s.d).mul s.x).add
    (b.mul (s.j.twice.sub s.p))
  have j := t.sub (((s.a.mul b).mul s.d).mul s.t)
  refine ⟨?_,carry j (by rw [g.h];ring) (by ring)⟩
  rw [g.combined]
  convert h.1 using 2
  ring

omit [CharZero (ResidueField A)] in
theorem delta_scale :
    reads A (w.errX/ρ^2) (q*d*red A w.r+d^2*f^2*red A w.s) ∧
    reads A (w.errX/ρ) 0 := by
  have h := ((neg_read (s.v.mul (square_read a))).add ((b.mul a).mul
    (reads.of_le s.r))).add (((square_read a).mul (square_read s.x)).mul (reads.of_le s.s))
  have t := ((neg_read ((s.v.mul a).mul s.d)).add ((b.mul s.d).mul
    (reads.of_le s.r))).add (((a.mul s.d).mul (square_read s.x)).mul (reads.of_le s.s))
  have e : w.errX= -w.v*w.d^2+w.q*w.d*w.r+w.d^2*w.x^2*w.s := by
    unfold errX
    linear_combination g.tenth
  exact ⟨carry h (by rw [e];ring) (by ring),carry t (by rw [e];ring) (by ring)⟩

theorem normalized_high :
    reads A (w.highN/ρ) 0 ∧ reads A (w.highJ/ρ) 0 ∧ reads A (w.highB/ρ) 0 := by
  have l := (linear_values g s a b).1
  have e := (cubic_order g s a b).2
  have u : reads A (w.k*w.l/ρ) 0 := carry (s.k.mul l) (by ring) (by ring)
  exact ⟨s.en.vanish e u,s.ej.vanish e u,s.eb.vanish e u⟩

theorem norm_N {F : ResidueField A} (n : ρ≠0) (u : reads A ρ 0) (y : reads A (w.f/ρ) F) :
    reads A (w.n/ρ) (-2*F/3+(3*d+2*q)*L/4) := by
  have f₀ : f=0 := read_eq s.f₀ (self_small u n y.1)
  have e := (normalized_high g s a b).1
  have l := (linear_values g s a b).1
  have c := (e.sub (div_read y.twice (num3 A) (by norm_num))).add (l.mul (s.keyN f₀))
  apply carry c
  · unfold highN
    ring
  ring

#print axioms linear_values
#print axioms cubic_order
#print axioms delta_scale
#print axioms normalized_high
#print axioms norm_N
end

end Point

end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
