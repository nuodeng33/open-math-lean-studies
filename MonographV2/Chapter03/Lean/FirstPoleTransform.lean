import FirstPoleUnitScale
import FirstPoleProfile

/-! Reduction of a cubic row in the two reciprocal charts.
The last two coordinates are kept separate from the cubic. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

structure CubicRow (K : Type) where
  q : K
  m : K
  n : K
  e : K
  z : K
  d : K

namespace CubicRow
variable {K : Type} [Field K] {A : ValuationSubring K} {x a b : K}
variable (r : CubicRow K)

structure Integral (A : ValuationSubring K) : Prop where
  q : A.valuation r.q≤1
  m : A.valuation r.m≤1
  n : A.valuation r.n≤1
  e : A.valuation r.e≤1
  z : A.valuation r.z≤1
  d : A.valuation r.d≤1

def run (x : K) := r.q+x*(r.m+x*(r.n+x*r.e))

def reverse : CubicRow K := ⟨r.e,r.n,r.m,r.q,r.z,r.d⟩

def equation (x a b : K) := r.run x+b*r.z=a*r.d

variable {r}

theorem Integral.reverse (h : r.Integral A) : r.reverse.Integral A :=
  ⟨h.e,h.n,h.m,h.q,h.z,h.d⟩

theorem Integral.bound (h : r.Integral A) (hx : A.valuation x≤1) :
    A.valuation (r.run x)≤1 := by
  exact A.valuation.map_add_le h.q (Six.times_bounded A.valuation hx
    (A.valuation.map_add_le h.m (Six.times_bounded A.valuation hx
      (A.valuation.map_add_le h.n (Six.times_bounded A.valuation hx h.e)))))

theorem Integral.limit (h : r.Integral A) (hx : A.valuation x<1) :
    red A (r.run x)=red A r.q := by
  apply (red_congr (h.bound hx.le) h.q).mpr
  rw [run,add_sub_cancel_left,map_mul]
  have t := A.valuation.map_add_le h.m (Six.times_bounded A.valuation hx.le
    (A.valuation.map_add_le h.n (Six.times_bounded A.valuation hx.le h.e)))
  exact (mul_le_of_le_one_right zero_le t).trans_lt hx

theorem equation.flip (h : r.equation x a b) (hx : x≠0) :
    r.reverse.equation x⁻¹ (a/x^3) (b/x^3) := by
  unfold equation run at *
  dsimp only [reverse]
  field_simp
  linear_combination h

theorem equation.small (h : r.equation x a b) (f : r.Integral A)
    (hx : A.valuation x<1) (ha : A.valuation a≤1) (hb : A.valuation b≤1) :
    red A r.q+red A b*red A r.z-red A a*red A r.d=0 := by
  rw [←f.limit hx,←red_mul hb f.z,←red_mul ha f.d,
      ←red_add (f.bound hx.le) (Six.times_bounded A.valuation hb f.z)]
  exact sub_eq_zero.mpr (congrArg (red A) h)

theorem equation.bound (h : r.equation x a b) (f : r.Integral A)
    (hd : r.d=1) (hx : A.valuation x≤1) (hb : A.valuation b≤1) :
    A.valuation a≤1 := by
  unfold equation at h
  rw [hd,mul_one] at h
  rw [←h]
  exact A.valuation.map_add_le (f.bound hx) (Six.times_bounded A.valuation hb f.z)

theorem equation.steep {v : CubicRow K} (h : r.equation x a b) (k : v.equation x a b)
    (f : r.Integral A) (g : v.Integral A) (hd : r.d=1)
    (hx : A.valuation x≤1) (hb : 1 < A.valuation b) :
    red A v.z=red A v.d*red A r.z := by
  have he : b*(v.z-v.d*r.z)=v.d*r.run x-v.run x := by
    unfold equation at h k
    rw [hd,mul_one] at h
    linear_combination k-v.d*h
  have l := A.valuation.map_sub_le (Six.times_bounded A.valuation g.d (f.bound hx)) (g.bound hx)
  rw [←he] at l
  rw [←red_mul g.d f.z,red_congr g.z (Six.times_bounded A.valuation g.d f.z)]
  exact tiny_factor zero_lt_one hb l

#print axioms Integral.limit
#print axioms equation.flip
#print axioms equation.small
#print axioms equation.steep
end CubicRow
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
