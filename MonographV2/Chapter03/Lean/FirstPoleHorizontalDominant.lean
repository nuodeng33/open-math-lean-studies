import FirstPoleHorizontalBasics

/-! If the sixth entry dominates both displacements, the eleventh equation fixes its rescaled seventh column. The two displacements may have different orders. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 5300000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Horizontal

open Linear
namespace Point

section
variable {w : Point K} {A : ValuationSubring K}
variable [CharZero (ResidueField A)]
variable {f D L U : ResidueField A} {ρ : K}
variable (g : w.Equations) (s : w.Limits A f D L U)
variable {d q : ResidueField A}
variable (a : reads A (w.d/ρ) d) (b : reads A (w.q/ρ) q)

variable (nr : ρ≠0) (nf : w.f≠0) (tiny : reads A (ρ/w.f) 0)
include g s a b nr nf tiny

theorem major_data :
    reads A (w.x/w.f) 1 ∧ reads A (w.n/w.f) (-2/3) ∧
    reads A (w.m/(ρ*w.f)) (2*d+10*q/3) ∧
    reads A (w.p*w.q/(ρ^2*w.f)) (2*d^2-4*q*d/3) ∧
    reads A (w.j*w.q/(ρ^2*w.f)) (2*d^2-4*q*d/3+q*(2*d+10*q/3)) := by
  have d0 : reads A (w.d/w.f) 0 := carry (a.mul tiny)
    (by field_simp [nr]) (by ring)
  have q0 : reads A (w.q/w.f) 0 := carry (b.mul tiny)
    (by field_simp [nr]) (by ring)
  have x : reads A (w.x/w.f) 1 := by
    have e := (delta_scale g s d0 q0).2.add (read_unit nf A)
    apply carry e
    · unfold errX
      ring
    ring
  have n : reads A (w.n/w.f) (-2/3) := by
    have l := (linear_values g s d0 q0).1
    have w₀ := ((normalized_high g s d0 q0).1.sub
      (div_read (read_unit nf A).twice (num3 A) (by norm_num))).add (l.mul (reads.of_le s.n₀))
    apply carry w₀
    · unfold highN
      ring
    ring
  have m : reads A (w.m/(ρ*w.f)) (2*d+10*q/3) := by
    have e := ((a.mul (x.add (read_unit nf A))).add
      (b.mul ((((num4 A).mul (read_unit nf A))).add n))).add
      ((b.mul d0).mul (reads.of_le s.m₀))
    exact carry e (by rw [g.m];ring) (by ring)
  have p : reads A (w.p*w.q/(ρ^2*w.f)) (2*d^2-4*q*d/3) := by
    have e := ((square_read a).twice.mul x).add
      (((s.a.mul b).mul a).mul (n.add (d0.mul s.y)))
    exact carry e (by rw [mul_comm w.p w.q,g.eleventh];ring) (by ring)
  refine ⟨x,n,m,p,?_⟩
  apply carry (p.add (b.mul m))
  · unfold Point.m
    ring
  ring

#print axioms major_data
end

section
variable {w : Point K} {A : ValuationSubring K}
variable [CharZero (ResidueField A)]
variable {f D L U : ResidueField A} {ρ : K}
variable (g : w.Equations) (s : w.Limits A f D L U)

variable {d : ResidueField A}
variable (a : reads A (w.d/w.q) d) (nf : w.f≠0) (tiny : reads A (w.q/w.f) 0)

include g s a nf tiny in
theorem major_fifth :
    reads A (w.p/(w.q*w.f)) (2*d^2-4*d/3) ∧
    reads A (w.j/(w.q*w.f)) (2*d^2-4*d/3+2*d+10/3) ∧
    A.valuation (w.α*w.q)=1 := by
  obtain ⟨_,n,_,p,j⟩ := major_data g s a (read_unit s.nq A) s.nq nf tiny
  have x : reads A (w.p/(w.q*w.f)) (2*d^2-4*d/3) :=
    carry p (by field_simp [s.nq]) (by ring)
  have z : reads A (w.j/(w.q*w.f)) (2*d^2-4*d/3+2*d+10/3) :=
    carry j (by field_simp [s.nq]) (by ring)
  have dj := (s.ratio a.1).1
  rw [a.2] at dj
  have nz : 2*d^2-4*d/3+2*d+10/3≠0 := quadratic rfl rfl dj
  have nn : A.valuation (w.n/w.f)=1 := val_unit n (by norm_num)
  have e : w.α*w.q*(w.j/(w.q*w.f))=w.n/w.f := by
    rw [←g.j]
    field_simp [s.nq]
  rw [←e,map_mul,val_unit z nz,mul_one] at nn
  exact ⟨x,z,nn⟩

#print axioms major_fifth
end


section
variable {w : Point K} {A : ValuationSubring K}
variable [CharZero (ResidueField A)]
variable {f D L U : ResidueField A} {ρ : K}
variable (g : w.Equations) (s : w.Limits A f D L U)

variable {d : ResidueField A}
variable (a : reads A (w.d/w.q) d) (nf : w.f≠0) (tiny : reads A (w.q/w.f) 0)
include g s a nf tiny

theorem major_six : reads A (w.b₆/w.f) 0 := by
  obtain ⟨_,_,u⟩ := major_fifth g s a nf tiny
  have ha : A.valuation (w.α*w.q)≤1 := u.le
  have na : w.a≠0 := proper s.a (by norm_num)
  have q₀ := ((delta_scale g s a (read_unit s.nq A)).1)
  have d₀ : reads A (w.d/w.f) 0 := carry (a.mul tiny)
    (by field_simp [s.nq]) (by ring)
  have err : reads A (w.errK/(w.q*w.f)) 0 := by
    have r := (reads.of_le s.k₀).sub ((reads.of_le s.l₀).mul s.f₀)
    have b := (((num3 A).mul d₀).mul (delta_scale g s a (read_unit s.nq A)).2).add
      (d₀.mul r)
    exact carry b (by rw [g.err];field_simp [s.nq]) (by ring)
  have diff : reads A (w.errX/(w.a*w.q)*w.q/w.f) 0 := by
    have k := div_read (q₀.mul (s.q.mul tiny)) s.a (by norm_num)
    apply carry k
    · field_simp [na,s.nq,nf]
    ring
  have r := reads.of_le ha
  have c := (reads.of_le s.c₆).mul (s.q.mul tiny)
  have i := ((reads.of_le s.a₆).mul tiny).add diff
  have v : reads A (w.b₆/w.f*(w.α*w.q)^2) 0 := by
    apply carry ((c.sub (r.mul i)).add ((third_read r).mul err))
    · have g₀ := g.six
      have j : (w.α*w.q)^3*(w.errK/(w.q*w.f))=w.α^3*w.errK*w.q^2/w.f := by
        field_simp [s.nq,nf]
      rw [j]
      linear_combination g₀*w.q^2/w.f
    ring
  apply vanish_of_product v (square_read r)
  exact pow_ne_zero _ (by intro e; exact (cut_zero (show reads A (w.α*w.q) 0 from ⟨ha,e⟩)).ne u)

theorem major_residual :
    reads A (w.D/w.f) (-2/3) ∧ reads A (w.t/w.f) (-4/3) := by
  have d₀ : reads A (w.d/w.f) 0 := carry (a.mul tiny)
    (by field_simp [s.nq]) (by ring)
  have b := major_six g s a nf tiny
  have u := (normalized_high g s d₀ tiny).2.2
  obtain ⟨l,k,_⟩ := linear_values g s d₀ tiny
  have r := ((read_unit nf A).mul (s.n₅.sub (onev A)))
  have t := div_read ((((num15 A).mul s.v).mul s.l).mul l) (num64 A) (by norm_num)
  have m : reads A (w.D/w.f) (-2/3) := by
    apply carry ((((b.sub r).add (k.mul (reads.of_le s.r₆))).sub t).sub u)
    · unfold highB
      ring
    ring
  refine ⟨m,?_⟩
  have z := s.roughT.vanish d₀ tiny
  exact carry ((z.add m).add ((read_unit nf A).mul s.limitT)) (by ring) (by ring)

theorem major_q : False := by
  let P := 2*d^2-4*d/3
  let J := P+2*d+10/3
  obtain ⟨p,j,_⟩ := major_fifth g s a nf tiny
  obtain ⟨x,n,_⟩ := major_data g s a (read_unit s.nq A) s.nq nf tiny
  have t := (major_residual g s a nf tiny).2
  have h : reads A (w.h/(w.q^2*w.f)) (4*d^2+2*J-P+8*d/3) := by
    have e := ((((num4 A).mul (square_read a)).mul x).add
      (j.twice.sub p)).sub ((s.a.mul a).mul t)
    apply carry e
    · rw [g.h]
      field_simp [s.nq,nf]
    unfold J P
    ring
  have q := cross_read p j n h (by
    simp only [div_mul_div_comm]
    rw [g.cross]
    ring)
  have dj := (s.ratio a.1).2
  rw [a.2] at dj
  exact dj (quartic (p:=P) (j:=J) rfl rfl q)

#print axioms major_six
#print axioms major_residual
#print axioms major_q
end

end Point

end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
