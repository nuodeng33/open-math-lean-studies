import NodeShift
import Mathlib.Tactic.Abel
import Mathlib.RingTheory.Nilpotent.Basic

open Matrix
namespace NodeLift
variable {R ι A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [DecidableEq ι] [Fintype ι]

theorem scale_cancel (q : R →+* A) (π : R →+* B) (e : R)
    (cancel : ∀ a : R, q (e * a) = 0 → π a = 0)
    (M : Matrix ι ι R) (h : q.mapMatrix (e • M) = 0) :
    π.mapMatrix M = 0 := by
  ext i j
  apply cancel
  exact congrArg (fun Z => Z i j) h

theorem reduce_det (q : R →+* A) (π : R →+* B) (e g z : R)
    (he : e*e=0) (cancel : ∀ a : R, q (e * a) = 0 → π a = 0)
    (h : q (z + e * g) = 0) : π z = 0 := by
  apply cancel
  rw [←show e * (z+e*g)=e*z by rw [mul_add,← mul_assoc,he,zero_mul,add_zero],
      map_mul,h,mul_zero]

theorem row_identity (X Y : Matrix ι ι R) (e g : R) :
    e • (X * Y - g • (1 : Matrix ι ι R)) =
        X * (X.adjugate + e • Y) - (X.det + e*g) • 1 := by
  rw [mul_add,mul_adjugate,Matrix.mul_smul,add_smul,smul_sub,smul_smul]
  abel

end NodeLift
