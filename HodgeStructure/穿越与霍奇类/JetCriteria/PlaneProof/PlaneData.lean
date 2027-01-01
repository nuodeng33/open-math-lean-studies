import Mathlib.Algebra.Algebra.Hom
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

noncomputable section
namespace Plane

variable {K T H : Type*} [Field K] [AddCommGroup T] [Module K T]
  [Ring H] [Algebra K H]

/-- Rational cohomology uses an associative ring, not a commutative ring.
eps reads degree zero and tr integrates the top degree. -/
structure Table (K T H : Type*) [Field K] [AddCommGroup T] [Module K T]
    [Ring H] [Algebra K H] where
  eps : H →ₐ[K] K
  tr : H →ₗ[K] K
  top : H
  evalTop : tr top = 1
  topMul : ∀ x, x * top = eps x • top
  B : T →ₗ[K] T →ₗ[K] K
  nondeg : ∀ x y, (∀ z, B x z = B y z) → x = y

/-- Multiplication by an odd middle plane has only scalar and top terms. -/
structure Slot (A : Table K T H) where
  f : T →ₗ[K] H
  d : H →ₗ[K] T
  aug : ∀ v, A.eps (f v) = 0
  zero : ∀ v, A.tr (f v) = 0
  left : ∀ x v, x * f v = A.eps x • f v + A.B (d x) v • A.top
  right : ∀ v x, f v * x = A.eps x • f v + A.B v (d x) • A.top

variable {A : Table K T H}

theorem trace_slot (a : Slot A) (x : H) (v : T) :
    A.tr (x * a.f v) = A.B (a.d x) v := by
  simp [a.left, A.evalTop, a.zero]

theorem kill_one (a : Slot A) : a.d 1 = 0 := by
  apply A.nondeg
  intro v
  rw [← trace_slot]
  simp [a.zero]

theorem read_product (a : Slot A) (x y : H) :
    a.d (x * y) = A.eps x • a.d y + A.eps y • a.d x := by
  apply A.nondeg
  intro v
  rw [← trace_slot, mul_assoc, a.left y, mul_add, mul_smul_comm,
      mul_smul_comm, A.topMul, map_add, map_smul, map_smul, map_smul,
      A.evalTop, trace_slot]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

def combine (f g : Slot A) (t : K) : Slot A where
  f := f.f + t • g.f
  d := f.d + t • g.d
  aug v := by simp [f.aug,g.aug]
  zero v := by simp [f.zero,g.zero]
  left x v := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_add,
      mul_smul_comm, f.left, g.left, map_add, map_smul, smul_eq_mul]
    rw [smul_add,smul_add,smul_comm t (A.eps x),add_smul,smul_smul,smul_smul]
    abel
  right v x := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, add_mul,
      smul_mul_assoc, f.right, g.right, map_add, map_smul, smul_eq_mul]
    rw [smul_add,smul_add,smul_comm t (A.eps x),add_smul,smul_smul,smul_smul]
    abel

end Plane
