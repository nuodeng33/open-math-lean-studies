import FirstPoleHorizontalPoint

/-! After comparison at d, retain the cubic contribution V = v d² in both f and m. Each next coefficient is determined by an exact equality. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 6500000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Horizontal

open Linear
namespace Point

section
variable {w : Point K} {A : ValuationSubring K}
variable [CharZero K] [CharZero (ResidueField A)]
variable {f D L U : ResidueField A} {ρ : K}
variable (g : w.Equations) (s : w.Limits A f D L U)

variable (b : reads A (w.q/w.d) 0) (u : reads A (w.f/w.d) 0) (y : reads A (w.D/w.d) 0)
include g s b u y

theorem d_x :
    reads A (w.x/w.q) (-3*L/4) ∧ reads A ((w.f-w.v*w.d^2)/w.q) (-3*L/4) := by
  obtain ⟨_,_,n,_⟩ := d_inverse g s b u y
  obtain ⟨_,_,p,_⟩ := d_first g s b u y
  have h := div_read (p.sub (s.a.mul (n.add s.y))) (num2 A) (by norm_num)
  have x : reads A (w.x/w.q) (-3*L/4) := by
    apply carry h
    · field_simp [s.nq,s.nd]
      linear_combination -g.eleventh
    ring
  refine ⟨x,?_⟩
  have m := ((square_read s.d).mul s.x).mul (reads.of_le s.s)
  have i := (x.sub (s.d.mul (reads.of_le s.r))).sub (m.mul x)
  apply carry i
  · field_simp [s.nq]
    linear_combination -g.tenth
  ring

theorem d_next :
    reads A (w.k/(w.q*w.d)) (-L/4) ∧
    reads A ((w.m-w.d*(w.v*w.d^2))/(w.q*w.d)) (-L/12) ∧
    reads A (w.h/(w.q*w.d^2)) L := by
  have a := read_unit s.nd A
  have z := read_eq s.f₀ (self_small s.d s.nd u.1)
  obtain ⟨x,f⟩ := d_x g s b u y
  obtain ⟨_,_,p,j⟩ := d_first g s b u y
  have n := (d_inverse g s b u y).2.2.1
  have t := (s.nextT s.nd s.d a b u).add y
  have i := (((num3 A).mul x).add u.twice).add (s.keyK z)
  have v := ((x.add f).add ((((num4 A).mul u).add n))).add (s.keyM z)
  have h := ((((num4 A).mul x).add (j.twice.sub p))).sub (s.a.mul t)
  refine ⟨carry i ?_ (by ring),carry v ?_ (by ring),carry h ?_ (by ring)⟩
  · rw [g.k]
    field_simp [s.nq,s.nd]
  · rw [g.m]
    field_simp [s.nq,s.nd]
    ring
  rw [g.h]
  field_simp [s.nq,s.nd]
  ring

theorem d_difference :
    reads A ((w.k-w.m+w.d*w.f)/(w.q*w.d)) (-11*L/12) := by
  obtain ⟨k,m,_⟩ := d_next g s b u y
  have f := (d_x g s b u y).2
  apply carry ((k.sub m).add f)
  · field_simp [s.nd,s.nq]
    ring
  ring

theorem d_adjusted :
    reads A ((w.a₃-w.D)/w.d) (-3*L) ∧
    reads A ((w.a₃-w.D+w.errM/(w.a*w.q)-w.d*(w.a₆+w.errX/(w.a*w.q)))/w.d)
      (-77*L/24) := by
  have r := read_unit s.nd A
  have t := (linear_values g s r b).1
  have z := read_eq s.f₀ (self_small s.d s.nd u.1)
  have l := read_eq s.D₀ (self_small s.d s.nd y.1)
  have x := (d_x g s b u y).1
  have j := d_difference g s b u y
  have v := s.nextA l s.nd s.d r b u
  have g₀ := div_read (j.add ((t.sub (onev A)).mul x)) s.a (by norm_num)
  have i := (v.sub (s.keyA₆ z)).add g₀
  refine ⟨carry v rfl (by ring),carry i ?_ (by ring)⟩
  have nz := proper s.a (by norm_num)
  unfold errX errM
  field_simp [s.nd,s.nq,nz]
  ring

#print axioms d_x
#print axioms d_next
#print axioms d_difference
#print axioms d_adjusted
end
end Point

end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
