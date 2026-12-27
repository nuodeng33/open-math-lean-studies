import FirstPoleHorizontalSquare
import FirstPoleHorizontalLimit

/-! Passage to the comparable-scale chart in the original two denominators. The equation in degree eleven determines p, with no cancellation of d or the inverse multiplier at the residue level. -/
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

variable {d F : ResidueField A}
variable (a : reads A (w.d/w.q) d) (u : reads A (w.f/w.q) F)

variable {Δ e : ResidueField A} (y : reads A (w.D/w.q) Δ) (n : w.α≠0)
variable (v : reads A (w.α⁻¹/w.q) e)

include g s a u n v

theorem q_rows :
    let b := 3*d+2
    let N := -2*F/3+b*L/4
    let j := e*N
    let p := 2*d^2*F+2*d*N
    let k := b*F+2*d*L
    let m := j-p
    reads A (w.p/w.q^2) p ∧ reads A (w.j/w.q^2) j ∧
    reads A (w.k/w.q^2) k ∧ reads A (w.m/w.q^2) m ∧ reads A (w.h/w.q^3) (e*p) ∧
    m=2*d*F+4*F+N+2*d*L/3 := by
  intro b N j p k m
  have b₀ := read_unit s.nq A
  have t := eleventh_value g s a b₀ s.nq s.q u
  have rp : reads A (w.p/w.q^2) p :=
    carry t (by field_simp [s.nq]) (by unfold p N b;ring)
  have rn := norm_N g s a b₀ s.nq s.q u
  have rj : reads A (w.j/w.q^2) j :=
    carry (v.mul rn) (by rw [inv_j g n];ring) (by unfold j N b;ring)
  obtain ⟨_,rk,rm,_⟩ := second_values g s a b₀ s.nq s.q u
  have mm : reads A (w.m/w.q^2) m := carry (rj.sub rp) (by unfold Point.m;ring) rfl
  refine ⟨rp,rj,carry rk rfl (by unfold k b;ring),mm,
    carry (v.mul rp) (by rw [inv_h g n];ring) rfl,?_⟩
  exact (read_eq mm rm).trans (by unfold N b;ring)

include y

theorem q_primary :
    let b := 3*d+2
    let N := -2*F/3+b*L/4
    let j := e*N
    let p := 2*d^2*F+2*d*N
    p+2*j=3*b*(Δ+2*F/3)/4 ∧
    e*p=4*d^2*F+2*j-p-2*d*(Δ-2*F/3-2*d*L-2*L/3) := by
  intro b N j p
  obtain ⟨rp,rj,_,_,rh,_⟩ := q_rows g s a u n v
  have b₀ := read_unit s.nq A
  have z := sum_value g s a b₀ s.nq s.q u y
  have w₀ := (second_values g s a b₀ s.nq s.q u).1
  have t := (s.nextT s.nq s.q a b₀ u).add y
  have h := ((((num4 A).mul (square_read a)).mul w₀).add
    (rj.twice.sub rp)).sub ((s.a.mul a).mul t)
  constructor
  · exact (compare_read (rp.add rj.twice) z (by ring)).trans (by unfold b;ring)
  have e₀ := compare_read rh h (by rw [g.h];field_simp [s.nq];ring)
  exact e₀.trans (by unfold j p N b;ring)

theorem q_six :
    e*(Δ+2*F/3)=e^2*L+2*d*L := by
  have z := read_eq s.f₀ (self_small s.q s.nq u.1)
  have b := read_unit s.nq A
  have h := ((s.keyA₆ z).add (div_read (delta_scale g s a b).2 s.a (by norm_num)))
  have u₆ := (b_normal g s a b s.nq s.q u).add y
  have k := (second_values g s a b s.nq s.q u).2.2.2.2
  have c := ((third_read v).mul s.q).mul (reads.of_le s.c₆)
  have r := ((c.sub ((square_read v).mul h)).sub (v.mul u₆)).add k
  have i := compare_read (zerov A) r (by
    have e₀ : w.errX/w.q/w.a=w.errX/(w.a*w.q) := by ring
    have e₁ : (w.b₆-w.D)/w.q+w.D/w.q=w.b₆/w.q := by ring
    have e₂ : (w.α⁻¹/w.q)^3*w.q=(w.α⁻¹)^3/w.q^2 := by field_simp [s.nq]
    rw [e₀,e₁,e₂]
    linear_combination inv_six g n / w.q^2)
  linear_combination i

#print axioms q_rows
#print axioms q_primary
#print axioms q_six
end
end Point

end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
