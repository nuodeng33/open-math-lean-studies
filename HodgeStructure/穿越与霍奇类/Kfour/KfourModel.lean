import KfourFirst
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Module.Basic

namespace Kfour
variable {K R : Type*} [AddCommGroup K] [CommRing R]

structure Model (K R : Type*) [AddCommGroup K] [CommRing R] where
  rk : K →+ ℤ
  ch₁ : K →+ R
  ch₂ : K →+ R
  ch₃ : K →+ R

def reads (M : Model K R) (v : K) (a : ℤ) (x y z : R) : Prop :=
  M.rk v = a ∧ M.ch₁ v = x ∧ M.ch₂ v = y ∧ M.ch₃ v = z

def image (M : Model K R) (a : ℤ) (x y z : R) : Prop :=
  ∃ v, reads M v a x y z

variable {M : Model K R} {a b : ℤ} {x y z u v w : R}

theorem plus (s : image M a x y z) (t : image M b u v w) :
    image M (a+b) (x+u) (y+v) (z+w) := by
  obtain ⟨i,hi,hj,hk,hl⟩ := s
  obtain ⟨j,pi,pj,pk,pl⟩ := t
  refine ⟨i+j,?_⟩
  simp [reads, map_add, hi,hj,hk,hl,pi,pj,pk,pl]

theorem times (k : ℤ) (s : image M a x y z) :
    image M (k*a) (k*x) (k*y) (k*z) := by
  obtain ⟨i,hi,hj,hk,hl⟩ := s
  refine ⟨k • i,?_⟩
  simp [reads, map_zsmul, hi,hj,hk,hl,zsmul_eq_mul]

theorem change {b' : ℤ} {u' v' w' : R} (s : image M a x y z)
    (e : a = b') (f : x = u') (g : y = v') (h : z = w') :
    image M b' u' v' w' := by rw [←e,←f,←g,←h]; exact s

def line (M : Model K R) (x : R) := image M 1 x (x^2) (x^3)

theorem shift (s : line M x) (o : line M 0) :
    image M 0 x (x^2) (x^3) := by
  simpa using plus s (times (-1) o)

theorem even (s : line M x) (t : line M (-x)) (o : line M 0) :
    image M 0 0 (2*x^2) 0 := by
  apply change (plus (shift s o) (shift t o)) <;> ring

end Kfour
