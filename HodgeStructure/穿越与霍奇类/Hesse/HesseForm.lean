import Mathlib.Algebra.DualNumber
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Field

noncomputable section
namespace CubicChart

variable {R : Type} [CommRing R]
open TrivSqZeroExt

def d3 (x y z k : R) : R :=
  (x*y-k*z*k*z)*z + k*x*k*y*k*z + k*z*k*x*k*y -
     x*k*x*k*x - y*k*y*k*y

def form (x y z k a b c d : R) : R :=
  let b₀ := a*(y*z-k*x*k*x) + b*(k*x*k*y-k*z*z) + c*(k*x*k*z-k*y*y)
  let b₁ := a*(k*x*k*y-k*z*z) + b*(x*z-k*y*k*y) + c*(k*y*k*z-k*x*x)
  let b₂ := a*(k*x*k*z-k*y*y) + b*(k*y*k*z-k*x*x) + c*(x*y-k*z*k*z)
  d3 x y z k * d - (a*b₀ + b*b₁ + c*b₂)

def pair (a b : R) : DualNumber R := (a,b)

omit [CommRing R] in
theorem fp (a b : R) : fst (pair a b) = a := rfl
omit [CommRing R] in
theorem sp (a b : R) : snd (pair a b) = b := rfl

def differential (x y z t a b c d u v w : R) : R :=
  let X : DualNumber R := (pair x u)
  let Y : DualNumber R := (pair y v)
  let Z : DualNumber R := (pair z w)
  snd (form X Y Z (pair 2 t) (X*X+TrivSqZeroExt.inr a) (Y*Y+TrivSqZeroExt.inr b) (pair 0 c) (pair 0 d))

def first (x y z t a b c d u v w : R) : R :=
  d3 x y z 2 * d
  - 2 * (x^2*(y*z-4*x^2) + y^2*(4*x*y-2*z^2))*a
  - 2 * (x^2*(4*x*y-2*z^2) + y^2*(x*z-4*y^2))*b
  - 2 * (x^2*(4*x*z-2*y^2) + y^2*(4*y*z-2*x^2))*c
  + t*(4*x^6+4*y^6-8*x^3*y^3+2*x^2*y^2*z^2)
  + u*(24*x^5-4*x^3*y*z-y^4*z-24*x^2*y^3+8*x*y^2*z^2)
  + v*(24*y^5-4*y^3*x*z-x^4*z-24*x^3*y^2+8*y*x^2*z^2)
  + w*(-x^4*y-x*y^4+8*x^2*y^2*z)

set_option maxHeartbeats 1200000 in
theorem formula (x y z t a b c d u v w : R) :
    differential x y z t a b c d u v w = first x y z t a b c d u v w := by
  simp only [differential,form,d3,first,snd_sub,snd_add,DualNumber.snd_mul,
    fst_mul,fst_sub,fst_add,fp,sp,fst_inr,snd_inr]
  ring


end CubicChart
