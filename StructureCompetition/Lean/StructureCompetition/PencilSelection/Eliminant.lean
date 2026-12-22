module

public import StructureCompetition.PencilSelection.Fifth

/-!
# A homogeneous degree-seven necessary condition for a product

ONE-DIRECTION-SHARED.md §§2–3, with the explicit specialization in
THREE-SHARED.md §2. Retain the omitted HL coefficient as one common
unknown. Two quadratic equations imply an exact eliminant which
also applies when the coefficient on T² is zero. Nothing is divided
by that coefficient or by a coordinate of an input difference.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
noncomputable section

structure Quadratic (R : Type*) where
  a : R
  b : R
  c : R

structure Gauge (R : Type*) where
  w₀ : R
  w₁ : R
  w₂ : R
  w₃ : R
  w₄ : R
  k₁ : R
  k₂ : R

structure Trace (R : Type*) where
  m : R
  a : R
  b : R
  c : R
  d : R
  p : R
  i : R
  j : R
  x : R
  y : R

variable {R : Type*} [CommRing R]

/-- A side uses one of the two directions X² and X in the old space.
The unknown is the cross coefficient between H and the quartic. -/
def side (m a b c p i x u v w k : R) : Quadratic R :=
  let N := 2*b*c+k*b^2
  let T := 2*a*b
  ⟨-8*u*w-4*v+2*k,
    -2*(a^2*w+N*u-4*m*(p*w+x*u))+T*v-2*a*c+4*m*i-k*T,
    2*(a^2*x+N*p-4*m*p*x)-T*i⟩

def relation (m z : R) (f : Quadratic R) : Prop :=
  m*f.a*z^2+f.b*z+f.c = 0

def eliminate (m : R) (f g : Quadratic R) : R :=
  (f.a*g.b-g.a*f.b)*(f.b*g.c-g.b*f.c)-m*(f.a*g.c-g.a*f.c)^2

def obstruction (w : Gauge R) (s : Trace R) : R :=
  eliminate s.m
    (side s.m s.a s.b s.c s.p s.i s.x w.w₀ w.w₁ w.w₃ w.k₁)
    (side s.m s.a s.b s.d s.p s.j s.y w.w₀ w.w₂ w.w₄ w.k₂)

theorem eliminate_zero {m z : R} {f g : Quadratic R}
    (hf : relation m z f) (hg : relation m z g) : eliminate m f g = 0 := by
  have hc : f.c = -(m*f.a*z^2+f.b*z) := eq_neg_of_add_eq_zero_right hf
  have hd : g.c = -(m*g.a*z^2+g.b*z) := eq_neg_of_add_eq_zero_right hg
  unfold eliminate
  rw [hc,hd]
  ring

theorem side_zero (r s a b c d e f u v w k : R) :
    relation (r*s) (a*e+d*b)
      (side (r*s) (r*d+s*a) (r*e+s*b) (r*f+s*c)
        (a*d+u*(a*e+d*b)) (a*f+d*c+v*(a*e+d*b))
        (b*f+e*c+k*b*e+w*(a*e+d*b)) u v w k) := by
  simp only [relation,side]
  ring

def multiplyTrace (w : Gauge R) (r s a b c d e f g h : R) : Trace R :=
  let z := a*f+e*b
  ⟨r*s,r*e+s*a,r*f+s*b,r*g+s*c,r*h+s*d,
    a*e+w.w₀*z,a*g+e*c+w.w₁*z,a*h+e*d+w.w₂*z,
    b*g+f*c+w.k₁*b*f+w.w₃*z,b*h+f*d+w.k₂*b*f+w.w₄*z⟩

theorem obstruction_zero (w : Gauge R) (r s a b c d e f g h : R) :
    obstruction w (multiplyTrace w r s a b c d e f g h) = 0 :=
  eliminate_zero (side_zero r s a b c e f g w.w₀ w.w₁ w.w₃ w.k₁)
    (side_zero r s a b d e f h w.w₀ w.w₂ w.w₄ w.k₂)

def centerGauge : Gauge R := ⟨0,0,0,0,0,-1,0⟩

def centerTrace (a b c : R) : Trace R :=
  ⟨a,b,0,b,b,c,2*c,2*c,b,0⟩

theorem center_formula (a b c : R) :
    obstruction centerGauge (centerTrace a b c) = 16*b*(b^2-4*a*c)^3 := by
  simp only [obstruction,centerGauge,centerTrace,eliminate,side]
  ring

theorem center_positive (a b : ℝ) :
    obstruction centerGauge (centerTrace a b (-(a/4))) = 16*b*(a^2+b^2)^3 := by
  rw [center_formula]
  ring

theorem center_zero {a b : ℝ}
    (h : obstruction centerGauge (centerTrace a b (-(a/4))) = 0) : b = 0 := by
  rw [center_positive] at h
  by_contra hn
  have ht : 0 < a^2+b^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hn)
  exact (mul_ne_zero (mul_ne_zero (by norm_num) hn) (pow_ne_zero _ ht.ne')) h

end
end StructureCompetition.PencilSelection
