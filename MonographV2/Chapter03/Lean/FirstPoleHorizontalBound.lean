import FirstPoleHorizontalDominant

/-! The direction d dominates q. A weighted copy of the upper relation controls the contribution of D, without dividing by its residue. -/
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
variable [CharZero (ResidueField A)]
variable {f D L U : ResidueField A}
variable (g : w.Equations) (s : w.Limits A f D L U)

variable (small : reads A (w.q/w.d) 0) (nf : w.f≠0) (tiny : reads A (w.d/w.f) 0)
include g s small nf tiny

theorem major_d_cubic :
    let t := w.q/w.d
    reads A (t*w.p/(w.d*w.f)) 2 ∧
    reads A (t*w.j/(w.d*w.f)) 2 ∧
    reads A (t^2*w.h/(w.d^2*w.f)) (-6) := by
  intro t
  obtain ⟨_,n,_,p,j⟩ := major_data g s (read_unit s.nd A) small s.nd nf tiny
  have i : reads A (t*w.p/(w.d*w.f)) 2 := carry p (by unfold t;ring) (by ring)
  have k : reads A (t*w.j/(w.d*w.f)) 2 := carry j (by unfold t;ring) (by ring)
  have y : reads A (t^2*w.h/(w.d^2*w.f)*(w.n/w.f)) (2*2) := by
    apply carry (i.mul k) _ rfl
    linear_combination -t^2*g.cross/(w.d^2*w.f^2)
  have u := remove y n (by norm_num)
  exact ⟨i,k,carry u rfl (by norm_num)⟩

theorem major_d_upper :
    let t := w.q/w.d
    reads A (t^3*w.D/w.f) 0 := by
  intro t
  have one := read_unit s.nd A
  have tr := third_read small
  have q0 : reads A (w.q/w.f) 0 := carry (small.mul tiny)
    (by field_simp [s.nd]) (by ring)
  have l := (linear_values g s one small).1
  have lf := (linear_values g s tiny q0).1
  obtain ⟨p,j,h⟩ := major_d_cubic g s small nf tiny
  have hj : reads A (t^3*w.highJ/(w.d*w.f)) 0 := by
    obtain ⟨y,z,hy,hz,e⟩ := s.ej
    have b := (((small.mul s.d).mul h).mul (reads.of_le hy)).add
      (((tr.mul l).mul (linear_values g s tiny q0).2.1).mul (reads.of_le hz))
    apply carry b
    · rw [e]
      unfold t
      field_simp [nf,s.nd]
    ring
  have d0 := (square_read small).mul (p.add j.twice)
  have u := div_read (tr.mul (read_unit nf A)) (num2 A) (by norm_num)
  have v := div_read (((((num5 A).mul tr).mul s.v).mul s.l).mul lf) (num256 A) (by norm_num)
  have y : reads A (t^3*w.D/w.f*(3/4*(w.l/w.d))) 0 := by
    apply carry ((d0.sub hj).sub (l.mul (u.add v)))
    · unfold highJ t
      ring
    ring
  have n := (div_read (num3 A) (num4 A) (by norm_num)).mul l
  exact vanish_of_product y n (by norm_num)

theorem major_d : False := by
  let t := w.q/w.d
  have one := read_unit s.nd A
  have tr := third_read small
  have q0 : reads A (w.q/w.f) 0 := carry (small.mul tiny)
    (by field_simp [s.nd]) (by ring)
  obtain ⟨x,n,m,_⟩ := major_data g s one small s.nd nf tiny
  have y := major_d_upper g s small nf tiny
  have u := s.roughT.vanish tiny q0
  have back : reads A (t^3*w.t/w.f) 0 := by
    apply carry ((tr.mul u).add (y.add (tr.mul ((read_unit nf A).mul s.limitT))))
    · unfold t
      ring
    ring
  have h₀ := (major_d_cubic g s small nf tiny).2.2
  have h : reads A (t^2*w.h/(w.d^2*w.f)) 0 := by
    have v := (tr.mul (n.add (tiny.mul s.y))).sub back
    have e := ((((num6 A).mul (square_read small)).mul x).add (s.a.mul v)).add
      (tr.twice.mul m)
    apply carry e
    · rw [g.combined]
      unfold t
      field_simp [s.nd,nf]
    ring
  exact (by norm_num : (-6:ResidueField A)≠0) (read_eq h₀ h)

#print axioms major_d_cubic
#print axioms major_d_upper
#print axioms major_d
end

section
variable {w : Point K} {A : ValuationSubring K}
variable [CharZero (ResidueField A)]
variable {f D L U : ResidueField A} {ρ : K}
variable (g : w.Equations) (s : w.Limits A f D L U)
variable {d q : ResidueField A}
variable (a : reads A (w.d/ρ) d) (b : reads A (w.q/ρ) q)

include g s a b
theorem sixth_bounded : A.valuation (w.f/ρ)≤1 := by
  by_cases n : ρ=0
  · rw [n,div_zero,map_zero];exact zero_le
  rw [map_div₀]
  apply (div_le_one₀ (pos_of_ne_zero (A.valuation.ne_zero_iff.mpr n))).mpr
  by_contra! bad
  have nf := A.valuation.ne_zero_iff.mp (zero_le.trans_lt bad).ne'
  have hi (x : K) (e : A.valuation (x/ρ)≤1) : A.valuation x<A.valuation w.f := by
    rw [map_div₀] at e
    exact ((div_le_one₀ (pos_of_ne_zero (A.valuation.ne_zero_iff.mpr n))).mp e).trans_lt bad
  rcases le_or_gt (A.valuation w.d) (A.valuation w.q) with r|r
  · exact major_q g s (ratio_bounded s.nq r) nf (ratio_tiny (hi w.q b.1))
  exact major_d g s (ratio_tiny r) nf (ratio_tiny (hi w.d a.1))

#print axioms sixth_bounded
end

end Point

end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
