module

public import StructureCompetition.PencilSelection.TargetPencil

/-!
# A third homogeneous relation retaining the cubic row

ONE-DIRECTION-SHARED.md §§2–3. With the quadratic axis chosen so
that its square is old, the previously omitted cubic row supplies
one more equation in the same cross coefficient. No restriction on
the two operands is required.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

structure FullGauge (R : Type*) extends Gauge R where
  w₅ : R
  k₃ : R

structure FullTrace (R : Type*) extends Trace R where
  z : R

variable {R : Type*} [CommRing R]

def lastSide (m a b c d p i j z u v w t k : R) : Quadratic R :=
  let N := 2*c*d+k*b^2
  ⟨8*u*t-4*v*w-2*k,
    2*(a^2*t+u*N)-8*m*(p*t+u*z)-2*(a*c*w+a*d*v)+4*m*(i*w+v*j)+2*k*a*b,
    -2*(a^2*z+p*N)+8*m*p*z+2*(a*c*j+a*d*i)-4*m*i*j⟩

def threeSides (x y z : Quadratic R) :=
  (x.a*y.b-y.a*x.b)*z.c-(x.a*y.c-y.a*x.c)*z.b+(x.b*y.c-y.b*x.c)*z.a

def cubicTest (w : FullGauge R) (p : FullTrace R) :=
  threeSides
    (side p.m p.a p.b p.c p.p p.i p.x w.w₀ w.w₁ w.w₃ w.k₁)
    (side p.m p.a p.b p.d p.p p.j p.y w.w₀ w.w₂ w.w₄ w.k₂)
    (lastSide p.m p.a p.b p.c p.d p.p p.i p.j p.z w.w₀ w.w₁ w.w₂ w.w₅ w.k₃)

theorem threeSides_zero {x y z : Quadratic R} {m s : R}
    (hx : relation m s x) (hy : relation m s y) (hz : relation m s z) :
    threeSides x y z = 0 := by
  have hc : x.c = -(m*x.a*s^2+x.b*s) := eq_neg_of_add_eq_zero_right hx
  have hd : y.c = -(m*y.a*s^2+y.b*s) := eq_neg_of_add_eq_zero_right hy
  have he : z.c = -(m*z.a*s^2+z.b*s) := eq_neg_of_add_eq_zero_right hz
  unfold threeSides
  rw [hc,hd,he]
  ring

set_option maxHeartbeats 500000 in
theorem lastSide_zero (r s a b c d e f g h u v w t k : R) :
    let Z := a*f+e*b
    relation (r*s) Z
      (lastSide (r*s) (r*e+s*a) (r*f+s*b) (r*g+s*c) (r*h+s*d)
        (a*e+u*Z) (a*g+e*c+v*Z) (a*h+e*d+w*Z) (c*h+g*d+k*b*f+t*Z) u v w t k) := by
  simp only [relation,lastSide]
  ring

def productTrace (w : FullGauge R) (r s a b c d e f g h : R) : FullTrace R :=
  ⟨multiplyTrace w.toGauge r s a b c d e f g h,c*h+g*d+w.k₃*b*f+w.w₅*(a*f+e*b)⟩

theorem cubicTest_zero (w : FullGauge R) (r s a b c d e f g h : R) :
    cubicTest w (productTrace w r s a b c d e f g h) = 0 :=
  threeSides_zero (side_zero r s a b c e f g w.w₀ w.w₁ w.w₃ w.k₁)
    (side_zero r s a b d e f h w.w₀ w.w₂ w.w₄ w.k₂)
    (lastSide_zero r s a b c d e f g h w.w₀ w.w₁ w.w₂ w.w₅ w.k₃)

end
end StructureCompetition.PencilSelection
