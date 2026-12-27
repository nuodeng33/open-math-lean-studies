import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.Ring

/-! Both valuation cutoffs. The first is forced by the homogeneous
equations with labels zero. On its closed side the common face controls
the six coordinates that change weight. No integral assumption on u is
part of this argument. -/
namespace MF25.ReflectionSixthPacket.Lift
noncomputable section
set_option maxHeartbeats 120480
set_option maxRecDepth 2048

variable {E R : Type} [Field E] [CommRing R] [Algebra ℚ R] [CharZero E]

theorem left_const (φ : R →+* E) (x y : R) :
    φ (x-algebraMap ℚ R (3/8)*y)=φ x-3*φ y/8 := by
  have a : algebraMap ℚ E (3/8)=3/8 := by rw [map_div₀,map_ofNat,map_ofNat]
  rw [map_sub,map_mul,φ.map_rat_algebraMap,a]
  ring

theorem right_const (φ : R →+* E) (x y : R) :
    φ (x-algebraMap ℚ R (1/16)*y)=φ x-φ y/16 := by
  have a : algebraMap ℚ E (1/16)=1/16 := by rw [map_div₀,map_one,map_ofNat]
  rw [map_sub,map_mul,φ.map_rat_algebraMap,a]
  ring

#print axioms left_const
#print axioms right_const

omit [CharZero E] in
theorem combine_first (x Z u y w : E) (h : x=Z^1*u) (t : u-3*y/8=(Z^3)^1*w) :
    x-3*Z*y/8=Z^4*w := by
  rw [h,show Z^1*u-3*Z*y/8=Z*(u-3*y/8) by ring,t]
  ring

omit [CharZero E] in
theorem combine_next (x Z u y w : E) (h : x=Z^1*u) (t : u-y/16=(Z^3)^1*w) :
    x-Z*y/16=Z^4*w := by
  rw [h,show Z^1*u-Z*y/16=Z*(u-y/16) by ring,t]
  ring

omit [CharZero E] in
theorem combine_plain (x Z u w : E) (h : x=Z^1*u) (t : u=(Z^3)^1*w) : x=Z^4*w := by
  rw [h,t]
  ring

omit [CharZero E] in
theorem combine_last (x Z u w : E) (h : x=Z^1*u) (t : u=(Z^3)^2*w) : x=Z^7*w := by
  rw [h,t]
  ring

#print axioms combine_first
#print axioms combine_next
#print axioms combine_plain
#print axioms combine_last

end
end MF25.ReflectionSixthPacket.Lift
