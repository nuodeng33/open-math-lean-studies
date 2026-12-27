import FirstPoleHorizontalBasics

/-! The first two orders at a scale bounding both displacements and the sixth entry. No ratio of two vanishing residue classes is taken. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 5500000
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


variable {F : ResidueField A} (nr : ρ≠0) (r : reads A ρ 0) (u : reads A (w.f/ρ) F)
include g s a b nr r u

theorem second_values :
    reads A (w.x/ρ) F ∧
    reads A (w.k/ρ^2) ((3*d+2*q)*F+2*q*d*L) ∧
    reads A (w.m/ρ^2) (2*d*F+q*(4*F+(-2*F/3+(3*d+2*q)*L/4))+2*q*d*L/3) ∧
    reads A (w.h/ρ^2) (-2*q*d*D) ∧
    reads A (w.errK/ρ^2) (2*q*d*L) := by
  have z := read_eq s.f₀ (self_small r nr u.1)
  have p := (delta_scale g s a b).2
  have x : reads A (w.x/ρ) F := carry (p.add u) (by unfold errX;ring) (by ring)
  have k := ((((num3 A).mul a).mul x).add (b.twice.mul u)).add ((b.mul a).mul (s.keyK z))
  have n := norm_N g s a b nr r u
  have m := ((a.mul (x.add u)).add (b.mul ((((num4 A).mul u).add n)))).add
    ((b.mul a).mul (s.keyM z))
  have h := ((((num6 A).mul (square_read a)).mul s.x).add
    (((s.a.mul b).mul a).mul ((s.n.add (s.d.mul s.y)).sub s.t))).add
    (b.twice.mul (linear_values g s a b).2.2)
  have e := (((num3 A).mul a).mul p).add
    ((b.mul a).mul ((s.keyK z).sub ((reads.of_le s.l₀).mul s.f₀)))
  exact ⟨x,carry k (by rw [g.k];ring) (by ring),carry m (by rw [g.m];ring) (by ring),
    carry h (by rw [g.combined];ring) (by rw [z];ring),
    carry e (by rw [g.err];ring) (by rw [z];ring)⟩

theorem b_normal :
    reads A ((w.b₆-w.D)/ρ) (2*F/3) := by
  have z := read_eq s.f₀ (self_small r nr u.1)
  obtain ⟨l,k,_⟩ := linear_values g s a b
  have e := (normalized_high g s a b).2.2
  have v := div_read ((((num15 A).mul s.v).mul s.l).mul l) (num64 A) (by norm_num)
  apply carry (((e.add (u.mul (s.n₅.sub (onev A)))).sub (k.mul (reads.of_le s.r₆))).add v)
  · unfold highB
    ring
  rw [z]
  ring

theorem eleventh_value :
    reads A (w.q*w.p/ρ^3) (2*d^2*F+2*q*d*(-2*F/3+(3*d+2*q)*L/4)) := by
  have x := (second_values g s a b nr r u).1
  have n := norm_N g s a b nr r u
  have t := (((num2 A).mul (square_read a)).mul x).add
    (((s.a.mul b).mul a).mul (n.add (a.mul s.y)))
  exact carry t (by rw [g.eleventh];ring) (by ring)

theorem total_cubic {Δ : ResidueField A} (y : reads A (w.D/ρ) Δ) :
    reads A (w.h/ρ^3)
      (6*d^2*F+2*q*d*((-2*F/3+(3*d+2*q)*L/4)-(Δ+(-2*F/3-2*d*L-2*q*L/3)))+
        2*q*(2*d*F+q*(4*F+(-2*F/3+(3*d+2*q)*L/4))+2*q*d*L/3)) := by
  obtain ⟨x,_,m,_⟩ := second_values g s a b nr r u
  have n := norm_N g s a b nr r u
  have t := (s.nextT nr r a b u).add y
  have v := ((n.add (a.mul s.y)).sub t)
  have h := ((((num6 A).mul (square_read a)).mul x).add
    (((s.a.mul b).mul a).mul v)).add (b.twice.mul m)
  exact carry h (by rw [g.combined];ring) (by ring)

theorem sum_value {Δ : ResidueField A} (y : reads A (w.D/ρ) Δ) :
    reads A ((w.p+2*w.j)/ρ^2) (3*(3*d+2*q)*(Δ+2*F/3)/4) := by
  have z := read_eq s.D₀ (self_small r nr y.1)
  obtain ⟨_,k,_,h,_⟩ := second_values g s a b nr r u
  have l := (linear_values g s a b).1
  have hk : reads A (w.k*w.l/ρ^2) 0 := carry (k.mul s.l) (by ring) (by ring)
  rw [z,mul_zero] at h
  have v := s.ej.vanish h hk
  have t := div_read ((((num5 A).mul s.v).mul l).mul s.l) (num256 A) (by norm_num)
  have i := ((div_read ((num3 A).mul y) (num4 A) (by norm_num)).add
    (div_read u (num2 A) (by norm_num))).add t
  exact carry (v.add (l.mul i)) (by unfold highJ;ring) (by ring)

#print axioms second_values
#print axioms b_normal
#print axioms eleventh_value
#print axioms total_cubic
#print axioms sum_value
end
end Point

end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
