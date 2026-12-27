import FirstPoleHorizontalSquare

/-! Bounds on the high row when the difference D dominates the two displacements. The product constraint handles the chart where q is negligible. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 6300000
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
variable {d q : ResidueField A}
variable (a : reads A (w.d/ρ) d) (b : reads A (w.q/ρ) q)


variable {F : ResidueField A} (nr : ρ≠0) (r : reads A ρ 0) (u : reads A (w.f/ρ) F)
variable (nD : w.D≠0) (t : reads A (ρ/w.D) 0)

include g s a b nr r u nD t

omit [CharZero K] in
theorem large_values :
    reads A (w.h/(ρ^2*w.D)) (-2*q*d) ∧
    reads A (w.m/(ρ*w.D)) 0 ∧
    reads A ((w.p+2*w.j)/(ρ*w.D)) (3*(3*d+2*q)/4) := by
  have shrink {x : K} {v : ResidueField A} (e : reads A (x/ρ) v) :
      reads A (x/w.D) 0 :=
    carry (e.mul t) (by field_simp [nr]) (by ring)
  have shift {x : K} {v : ResidueField A} (e : reads A (x/ρ^2) v) :
      reads A (x/(ρ*w.D)) 0 :=
    carry (e.mul t) (by field_simp [nr]) (by ring)
  obtain ⟨x,k,m,h,_⟩ := second_values g s a b nr r u
  have n := shrink (norm_N g s a b nr r u)
  have l := (linear_values g s a b).1
  have T : reads A (w.t/w.D) 1 := carry
    ((shrink (s.nextT nr r a b u)).add (read_unit nD A)) (by ring) (by ring)
  have H := ((((num6 A).mul (square_read a)).mul (shrink x)).add
    (((s.a.mul b).mul a).mul ((n.add ((shrink a).mul s.y)).sub T))).add
    (b.twice.mul (shift m))
  refine ⟨carry H (by rw [g.combined];ring) (by ring),shift m,?_⟩
  have hk : reads A (w.k*w.l/(ρ*w.D)) 0 := carry ((shift k).mul s.l) (by ring) (by ring)
  have v := s.ej.vanish (shift h) hk
  have e := div_read ((((num5 A).mul s.v).mul (shrink l)).mul s.l) (num256 A) (by norm_num)
  have i := ((div_read ((num3 A).mul (read_unit nD A)) (num4 A) (by norm_num)).add
    (div_read (shrink u) (num2 A) (by norm_num))).add e
  exact carry (v.add (l.mul i)) (by unfold highJ;ring) (by ring)

omit [CharZero K] in
theorem large_low :
    reads A (w.q*w.p/(ρ^2*w.D)) 0 := by
  apply carry ((eleventh_value g s a b nr r u).mul t)
  · field_simp [nr,nD]
  ring

theorem large_limits :
    reads A (w.p/(ρ*w.D)) ((3*d+2*q)/4) ∧
    reads A (w.j/(ρ*w.D)) ((3*d+2*q)/4) := by
  obtain ⟨_,m,v⟩ := large_values g s a b nr r u nD t
  have p := div_read (v.sub m.twice) (num3 A) (by norm_num)
  have j := div_read (v.add m) (num3 A) (by norm_num)
  constructor
  · apply carry p
    · unfold Point.m
      ring
    ring
  apply carry j
  · unfold Point.m
    ring
  ring

#print axioms large_values
#print axioms large_low
#print axioms large_limits
end

section
variable {w : Point K} {A : ValuationSubring K}
variable [CharZero K] [CharZero (ResidueField A)]
variable {f D L U : ResidueField A} {ρ : K}
variable (g : w.Equations) (s : w.Limits A f D L U)

variable {F : ResidueField A}

include g s
theorem large_d (b : reads A (w.q/w.d) 0) (u : reads A (w.f/w.d) F)
    (nD : w.D≠0) (t : reads A (w.d/w.D) 0) : False := by
  have a := read_unit s.nd A
  obtain ⟨p,j⟩ := large_limits g s a b s.nd s.d u nD t
  have n : reads A (w.n/w.D) 0 :=
    carry ((norm_N g s a b s.nd s.d u).mul t) (by field_simp [s.nd]) (by ring)
  have h := (large_values g s a b s.nd s.d u nD t).1
  have e := cross_read p j n h (by
    simp only [div_mul_div_comm]
    rw [g.cross]
    ring)
  norm_num at e

theorem large_q {d : ResidueField A} (a : reads A (w.d/w.q) d)
    (u : reads A (w.f/w.q) F) (nD : w.D≠0) (t : reads A (w.q/w.D) 0) :
    d= -2/3 ∧ reads A (w.h/(w.q^2*w.D)) (4/3) := by
  have b := read_unit s.nq A
  have p := (large_limits g s a b s.nq s.q u nD t).1
  have i := large_low g s a b s.nq s.q u nD t
  have x := compare_read p i (by field_simp [s.nq])
  have v : d= -2/3 := by linear_combination 4*x/3
  have h := (large_values g s a b s.nq s.q u nD t).1
  exact ⟨v,carry h rfl (by rw [v];ring)⟩

#print axioms large_d
#print axioms large_q
end
end Point

end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
