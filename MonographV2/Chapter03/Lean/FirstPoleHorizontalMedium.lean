import FirstPoleHorizontalCases

/-! Scale all four columns of the last quotient at once. The coefficient n₅ is retained in the mixed column until its residual value is used. -/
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
variable [CharZero (ResidueField A)]
variable {f D L U : ResidueField A} {ρ : K}
variable (g : w.Equations) (s : w.Limits A f D L U)

variable {d F : ResidueField A}
variable (a : reads A (w.d/w.q) d) (u : reads A (w.f/w.q) F)

variable {Δ e : ResidueField A} (y : reads A (w.D/w.q) Δ) (n : w.α≠0)
variable (v : reads A (w.α⁻¹/w.q) e)

include g s a u y n v

theorem q_mixed :
    let b := 3*d+2
    let N := -2*F/3+b*L/4
    let j := e*N
    let p := 2*d^2*F+2*d*N
    let k := b*F+2*d*L
    let m := j-p
    reads A ((w.a₃+w.errM/(w.a*w.q))/w.q)
        (Δ-2*F/3-b*L+(k-m+b*F)/2) ∧
    reads A (w.b₃/w.q^2) (b*(Δ-F)-5*k/3+5*m/3) := by
  intro b N j p k m
  have b₀ := read_unit s.nq A
  have z := read_eq s.D₀ (self_small s.q s.nq y.1)
  have h := (s.nextA z s.nq s.q a b₀ u).add y
  obtain ⟨_,_,rk,rm,_⟩ := q_rows g s a u n v
  obtain ⟨rx,_,_,rh,_⟩ := second_values g s a b₀ s.nq s.q u
  have l : reads A (w.l/w.q) b :=
    carry (linear_values g s a b₀).1 rfl (by unfold b;ring)
  have x := div_read ((rk.sub rm).add (l.mul rx)) s.a (by norm_num)
  have B := (b_normal g s a b₀ s.nq s.q u).add y
  have p₃ := ((l.mul B).sub (((rk.add (l.mul u)).sub rm).mul s.n₅)).sub
    (rh.mul (reads.of_le s.r₃))
  constructor
  · apply carry (h.add x)
    · unfold errM
      ring
    unfold m j N k p b
    ring
  apply carry p₃
  · rw [g.b]
    ring
  rw [z]
  unfold m j N k p b
  ring

theorem q_three :
    let b := 3*d+2
    let N := -2*F/3+b*L/4
    let j := e*N
    let p := 2*d^2*F+2*d*N
    let k := b*F+2*d*L
    let m := j-p
    0=2*e^3*L/3-e^2*(Δ-2*F/3-b*L+(k-m+b*F)/2)-
      e*(b*(Δ-F)-5*k/3+5*m/3)+2*k*b-e*p-b*m := by
  intro b N j p k m
  obtain ⟨x,B⟩ := q_mixed g s a u y n v
  obtain ⟨_,_,rk,rm,rh,_⟩ := q_rows g s a u n v
  have z := read_eq s.f₀ (self_small s.q s.nq u.1)
  have l := (linear_values g s a (read_unit s.nq A)).1
  have c := (third_read v).mul (s.keyC₃ z)
  have k₃ := ((rk.twice.mul l).sub rh).sub (rm.mul l)
  have h := ((c.sub ((square_read v).mul x)).sub (v.mul B)).add k₃
  have a₀ := compare_read (zerov A) h (by linear_combination inv_three g n / w.q^3)
  apply a₀.trans
  unfold m j N k p b
  ring

theorem q_excluded : False := by
  have z := read_eq s.f₀ (self_small s.q s.nq u.1)
  have m := read_eq s.D₀ (self_small s.q s.nq y.1)
  have t := (s.separated z).1 m
  obtain ⟨e₁,e₂⟩ := q_primary g s a u y n v
  exact scaled_last d e F Δ L t (q_six g s a u y n v) e₁
    (q_rows g s a u n v).2.2.2.2.2 e₂ (q_three g s a u y n v)

#print axioms q_mixed
#print axioms q_three
#print axioms q_excluded
end
end Point

end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
