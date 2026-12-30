import IsoMukai
import Mathlib.Algebra.Module.Rat

namespace IsoMukai

section Cup

variable {K R : Type*} [CommRing K] [AddCommGroup R] [Module K R]
  (B : R →ₗ[K] R →ₗ[K] K)

/-- Even cup product on a marked surface in H⁰,H⁴,H² order. -/
def cup (x y : M K R) : M K R :=
  (x.1*y.1, x.1*y.2.1 + x.2.1*y.1 + pair B x.2.2 y.2.2,
    x.1 • y.2.2 + y.1 • x.2.2)

def top (x y : M K R) : K := (cup B x y).2.1

def sqrtTodd : M K R := (1,1,0)

/-- Multiply by 1+[pt]. The two factors of √td occur on opposite sides of
the projection formula. -/
def td (x : M K R) : M K R := (x.1,x.2.1+x.1,x.2.2)

theorem cup_sqrtTodd (x : M K R) : cup B x sqrtTodd = td x := by
  simp [cup, pair, sqrtTodd, td, add_comm]

omit [Module K R] in
theorem td_pt : td (pt : M K R) = pt := by simp [td,pt]

omit [AddCommGroup R] [Module K R] in
theorem td_incl (x : H K R) : td (incl x) = incl x := by simp [td,incl]

theorem top_pt (x : M K R) : top B x pt = x.1 := by
  simp [top, cup, pt, pair]

theorem top_incl (x : M K R) (z : H K R) : top B x (incl z) = pair B x.2.2 z := by
  simp [top, cup, incl]

end Cup

/-- Coefficients of 1, X, Y and XY modulo (X²,Y²), in half cohomological
degree. Evaluation contracts each degree-two component against a chosen
test class on its surface. -/
structure Jet where
  rank : ℚ
  left : ℚ
  right : ℚ
  mixed : ℚ

namespace Jet

def mul (a b : Jet) : Jet :=
  ⟨a.rank*b.rank, a.left*b.rank+a.rank*b.left, a.right*b.rank+a.rank*b.right,
    a.mixed*b.rank + a.left*b.right + a.right*b.left + a.rank*b.mixed⟩

def dual (a : Jet) : Jet := ⟨a.rank, -a.left, -a.right, a.mixed⟩

def restrict (a : Jet) : Jet := ⟨a.rank, 0, a.right, 0⟩

def exp (b : ℚ) : Jet := ⟨1,0,b,0⟩

theorem cancel_twist (a c : Jet) (b : ℚ) :
    (a.mul (exp b)).mul (c.mul (exp b)).dual = a.mul c.dual := by
  simp only [mul, exp, dual, mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

end Jet

section Kernel

variable {R : Type*} [AddCommGroup R] [Module ℤ R]

/-- Pair the twisted Chern character of a kernel with pullbacks of two
integral classes and integrate over the product. -/
abbrev Kernel (R : Type*) [AddCommGroup R] :=
  M ℤ R →ₗ[ℤ] M ℤ R →ₗ[ℤ] ℚ

def Induces (B : R →ₗ[ℤ] R →ₗ[ℤ] ℤ) (s d : ℤ) (j : Bool) (P : Kernel R) : Prop :=
  ∀ x y : M ℤ R, P (cup B x sqrtTodd) (cup B y sqrtTodd) = ((top B (g s d j x) y : ℤ) : ℚ)

def ch (P : Kernel R) (x z : H ℤ R) : Jet :=
  ⟨P pt pt, P (incl x) pt, P pt (incl z), P (incl x) (incl z)⟩

def qB (P : Kernel R) (z : H ℤ R) : ℚ := P pt (incl z)

def A (P : Kernel R) (z : H ℤ R) : Jet := ⟨P pt pt, 0, qB P z, 0⟩

def F (P : Kernel R) (x z : H ℤ R) : Jet :=
  (ch P x z).mul (A P z).dual

def w (s : ℤ) (P : Kernel R) (x z : H ℤ R) : Jet :=
  (ch P x z).mul (Jet.exp (-(z.1 : ℚ) / s))

omit [Module ℤ R] in
theorem restrict_ch (P : Kernel R) (x z : H ℤ R) :
    (ch P x z).restrict = A P z := rfl

omit [Module ℤ R] in
theorem F_twist (s : ℤ) (P : Kernel R) (x z : H ℤ R) :
    (w s P x z).mul (w s P x z).restrict.dual = F P x z := by
  have he : (w s P x z).restrict =
      (A P z).mul (Jet.exp (-(z.1 : ℚ) / s)) := by
    simp [w, ch, A, qB, Jet.mul, Jet.exp, Jet.restrict]
  rw [he, w, Jet.cancel_twist]
  rfl

variable {B : R →ₗ[ℤ] R →ₗ[ℤ] ℤ} {s d : ℤ} {j : Bool} {P : Kernel R}
  (hP : Induces B s d j P)

include hP

theorem ch00 : P pt pt = Cross.point s d j := by
  have e := hP pt pt
  rwa [cup_sqrtTodd, td_pt, top_pt, g_pt, ← point_eq s d] at e

theorem ch20 (x z : H ℤ R) :
    P (incl x) pt = (Cross.low s d j (row B x z) : ℚ) := by
  have e := hP (incl x) pt
  rwa [cup_sqrtTodd, cup_sqrtTodd, td_pt, td_incl, top_pt, low B s d j x z] at e

theorem ch02 (z : H ℤ R) : qB P z = (sign ℤ j : ℚ)*z.1 := by
  have e := hP pt (incl z)
  rw [cup_sqrtTodd, cup_sqrtTodd, td_pt, td_incl, top_incl, g_pt] at e
  simpa [qB, pair] using e

theorem ch22 (x z : H ℤ R) :
    P (incl x) (incl z) = (Cross.mix s d j (row B x z) (star z) : ℚ) := by
  have e := hP (incl x) (incl z)
  rwa [cup_sqrtTodd, cup_sqrtTodd, td_incl, td_incl, top_incl, mix] at e

theorem F20 (x z : H ℤ R) :
    (F P x z).left = Cross.point s d j * Cross.low s d j (row B x z) := by
  simp [F, ch, A, Jet.dual, Jet.mul, ch00 hP, ch20 hP x z, mul_comm]

theorem F22 (x z : H ℤ R) :
    (F P x z).mixed = Cross.ordinary s d j (row B x z) (star z) (qB P z) := by
  simp only [F, ch, A, Jet.dual, Jet.mul, ch00 hP, ch20 hP x z,
    ch22 hP, Cross.ordinary]
  ring

end Kernel

end IsoMukai
