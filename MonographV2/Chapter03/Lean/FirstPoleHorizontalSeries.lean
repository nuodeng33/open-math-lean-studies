import FirstPoleHorizontalSquare

/-! On the chart where d/q is integral, the two errors in the last equations are small. If both scaled multipliers vanish then separation at the initial point fails. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 6200000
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

include g s a u

theorem q_errors :
    reads A (w.errX/(w.a*w.q)) 0 ∧ reads A (w.errM/(w.a*w.q)) 0 ∧
    reads A (w.b₆-w.D) 0 := by
  have z := read_eq s.f₀ (self_small s.q s.nq u.1)
  have b := read_unit s.nq A
  have e := (delta_scale g s a b).2
  obtain ⟨l,k,m⟩ := linear_values g s a b
  have v := (k.sub m).add (l.mul s.x)
  have h := b_normal g s a b s.nq s.q u
  exact ⟨carry (div_read e s.a (by norm_num)) (by ring) (by ring),
    carry (div_read v s.a (by norm_num)) (by unfold errM;ring) (by rw [z];ring),
    self_small s.q s.nq h.1⟩

theorem q_last :
    reads A (2*w.k*w.l-w.h-w.m*w.l) 0 ∧ reads A w.b₃ 0 ∧ reads A w.errK 0 := by
  have t := s.j.sub s.p
  have v := ((s.l.mul (reads.of_le s.b₆)).sub
    (((s.k.add (s.l.mul s.f₀)).sub t).mul s.n₅)).sub (s.h.mul (reads.of_le s.r₃))
  have x := (second_values g s a (read_unit s.nq A) s.nq s.q u).2.2.2.2
  exact ⟨carry (((s.k.twice.mul s.l).sub s.h).sub (t.mul s.l)) rfl (by ring),
    carry v g.b (by ring),
    self_small (carry (s.q.mul s.q) (pow_two _) (by ring))
      (pow_ne_zero 2 s.nq) x.1⟩

theorem bounded_multiplier {R : ResidueField A} (c : reads A w.α R) :
    R*D≠0 := by
  intro e
  have z := read_eq s.f₀ (self_small s.q s.nq u.1)
  obtain ⟨dx,dm,_⟩ := q_errors g s a u
  obtain ⟨t,j,k⟩ := q_last g s a u
  have v := (((s.keyC₃ z).sub (c.mul ((s.keyA₃ z).add dm))).sub
    ((square_read c).mul j)).add ((third_read c).mul t)
  have eq := compare_read (zerov A) v g.three
  have y : L=0 := by linear_combination -3*(eq-e)/2
  obtain ⟨n,m⟩ := s.separated z
  have r₀ := (mul_eq_zero.mp e).resolve_right (fun h => n h y)
  apply m y
  have h := (((s.keyC₆ z).sub (c.mul ((s.keyA₆ z).add dx))).sub
    ((square_read c).mul (reads.of_le s.b₆))).add ((third_read c).mul k)
  have eq₀ := compare_read (zerov A) h g.six
  rw [r₀] at eq₀
  linear_combination -eq₀

theorem q_obstruction (t : reads A (w.α*w.q) 0) (e : reads A (w.α*w.D) 0) :
    False := by
  have z := read_eq s.f₀ (self_small s.q s.nq u.1)
  rcases le_or_gt (A.valuation w.α) 1 with p|p
  · have h := reads.of_le p
    exact bounded_multiplier g s a u h (read_eq (h.mul s.D₀) e)
  have n := A.valuation.ne_zero_iff.mp (zero_lt_one.trans p).ne'
  have v : reads A w.α⁻¹ 0 := reads.of_lt (by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ p)
  have hD : D=0 := (compare_read s.D₀ (e.mul v) (by field_simp [n])).trans (by ring)
  apply (s.separated z).1 hD
  have b := read_unit s.nq A
  have i := b_normal g s a b s.nq s.q u
  have c : reads A (w.α*w.b₆) 0 := carry ((t.mul i).add e)
    (by field_simp [s.nq];ring) (by ring)
  have k := (second_values g s a b s.nq s.q u).2.2.2.2
  have m : reads A (w.α^2*w.errK) 0 := carry ((square_read t).mul k)
    (by field_simp [s.nq]) (by ring)
  have a₆ := (s.keyA₆ z).add (q_errors g s a u).1
  have q := ((((reads.of_le s.c₆).mul v).sub a₆).sub c).add m
  have o := compare_read (zerov A) q (by
    apply (mul_left_cancel₀ n)
    have u₀ : w.α*(w.c₆*w.α⁻¹)=w.c₆ := by field_simp [n]
    linear_combination g.six-u₀)
  linear_combination -o

#print axioms q_errors
#print axioms q_last
#print axioms bounded_multiplier
#print axioms q_obstruction
end
end Point

end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
