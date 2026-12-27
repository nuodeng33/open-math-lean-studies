import FirstPeakHigh

/-! The high rows split according to the size of the constant after the first rescaling. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Wide
variable {K : Type} [Field K] {A : ValuationSubring K} [CharZero (ResidueField A)]
    {w : RowInput K} {z a k l p : K} (m : Lens A w z) (u : Upper A w z a k l p)
    (ha : A.valuation a≤1) (hp : A.valuation p≤1)

include m u ha hp

theorem low_constant (h : A.valuation (z*w.c)≤1) :
    let t := red A (z*w.t)
    let s := red A (z*w.s)
    let r := red A (z*w.r)
    let c := red A (z*w.c)
    2*c*s=t^2*red A w.f+red A k*s^2-r^2 ∧
    c*(2*r)=t^2*red A w.g+red A l*s^2-2*red A a*s*r ∧ s*r=0 := by
  have b := reads.of_le h
  have e := b.twice.mul (reads.of_le m.s)
  have x := (((reads.of_lt m.small).mul (reads.of_le ha)).mul (reads.of_le hp))
  have d := b.mul ((reads.of_le m.r).twice.sub x)
  rw [zero_mul,zero_mul,sub_zero] at d
  have t := ((reads.of_lt m.small).mul b).mul (reads.of_le hp)
  rw [←mul_assoc,←sq,zero_mul,zero_mul] at t
  have h0 := u.eleven.2.symm.trans t.2
  rw [mul_assoc] at h0
  exact ⟨e.2.symm.trans u.ten.2,d.2.symm.trans u.nine.2,
    (mul_eq_zero.mp h0).resolve_left (by norm_num)⟩

theorem high_constant (h : 1<A.valuation (z*w.c)) :
    red A (z*w.s)=0 ∧ red A (z*w.r)=0 ∧ A.valuation (z^2*w.c*p)<1 := by
  have kill {x : K} {b : ResidueField A} (hx : reads A x b)
      (he : A.valuation ((z*w.c)*x)≤1) : b=0 := by
    rw [map_mul] at he
    rw [←hx.2,red_vanish hx.1]
    by_contra! n
    exact (not_lt_of_ge he) (h.trans_le (le_mul_of_one_le_right zero_le n))
  have s := kill (reads.of_le m.s).twice (by rw [mul_left_comm,←mul_assoc];exact u.ten.1)
  have s' := (mul_eq_zero.mp s).resolve_left (by norm_num)
  have d := ((reads.of_lt m.small).mul (reads.of_le ha)).mul (reads.of_le hp)
  have r := kill ((reads.of_le m.r).twice.sub d) u.nine.1
  rw [zero_mul,zero_mul,sub_zero] at r
  have n := u.eleven.2
  rw [s',mul_zero,zero_mul] at n
  exact ⟨s',(mul_eq_zero.mp r).resolve_left (by norm_num),(red_vanish u.eleven.1).mp n⟩

theorem active (unit : A.valuation (z*w.s)=1 ∨ A.valuation (z*w.r)=1) :
    A.valuation (z*w.c)≤1 := by
  by_contra! h
  obtain ⟨s,r,_⟩ := high_constant m u ha hp h
  rcases unit with e|e
  · exact ((red_vanish m.s).mp s).ne e
  exact ((red_vanish m.r).mp r).ne e

theorem first_limit (unit : A.valuation (z*w.s)=1 ∨ A.valuation (z*w.r)=1)
    (ht : A.valuation (z*w.t)<1) :
    red A (z*w.s)≠0 ∧ red A (z*w.r)=0 ∧ red A l=0 := by
  have b := active m u ha hp unit
  obtain ⟨x,y,c⟩ := low_constant m u ha hp b
  rw [(red_vanish m.t).mpr ht] at x y
  have s : red A (z*w.s)≠0 := by
    intro e
    rw [e] at x
    have r : red A (z*w.r)=0 := sq_eq_zero_iff.mp (by linear_combination x)
    rcases unit with h|h
    · exact ((red_vanish m.s).mp e).ne h
    exact ((red_vanish m.r).mp r).ne h
  have r := (mul_eq_zero.mp c).resolve_left s
  rw [r] at y
  exact ⟨s,r,(mul_eq_zero.mp (show red A l*red A (z*w.s)^2=0 by
    linear_combination -y)).resolve_right (pow_ne_zero _ s)⟩

#print axioms low_constant
#print axioms high_constant
#print axioms active
#print axioms first_limit
end Wide
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
