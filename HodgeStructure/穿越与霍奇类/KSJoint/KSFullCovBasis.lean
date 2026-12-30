import KSFullHolActual
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Matrix.Basis

namespace KSCov
open KSLocal KSKoszul
open scoped Matrix Kronecker Manifold ContDiff
noncomputable section

structure Change (I R : Type*) [Fintype I] [DecidableEq I] [CommRing R] where
  A : PairBox I R
  B : PairBox I R
  left : B*A = 1
  right : A*B = 1

namespace Change
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

def rev (u : Change I R) : Change I R := ⟨u.B,u.A,u.right,u.left⟩

def hom (u v : Change I R) : PairBox I R ≃ₗ[R] PairBox I R where
  toFun X := u.A*X*v.B
  invFun X := u.B*X*v.A
  map_add' := by intro X Y; rw [mul_add,add_mul]
  map_smul' := by intro r X; rw [mul_smul_comm,smul_mul_assoc];rfl
  left_inv := by
    intro X
    dsimp only
    rw [←mul_assoc,←mul_assoc,u.left,one_mul,mul_assoc,v.left,mul_one]
  right_inv := by
    intro X
    dsimp only
    rw [←mul_assoc,←mul_assoc,u.right,one_mul,mul_assoc,v.right,mul_one]

theorem value (u v : Change I R) (X : PairBox I R) : hom u v X = u.A*X*v.B := rfl

theorem unit (u : Change I R) : hom u u 1 = 1 := by rw [value,mul_one,u.right]

theorem fusion (u v w : Change I R) (X Y : PairBox I R) :
    hom u v X * hom v w Y = hom u w (X*Y) := by
  rw [value,value,value,mul_assoc,
    ←mul_assoc v.B,←mul_assoc v.B,v.left,one_mul,←mul_assoc,mul_assoc u.A]

theorem trace (u : Change I R) (X : PairBox I R) : last (hom u u X) = last X := by
  change (u.A*X*u.B).trace = X.trace
  rw [Matrix.trace_mul_cycle,u.left,one_mul]

def cross (u v : Change I R) : Change (I × I) R where
  A := u.A ⊗ₖ v.A
  B := u.B ⊗ₖ v.B
  left := by rw [←Matrix.mul_kronecker_mul,u.left,v.left,Matrix.one_kronecker_one]
  right := by rw [←Matrix.mul_kronecker_mul,u.right,v.right,Matrix.one_kronecker_one]

def flatten : FourBox I R ≃ₗ[R] PairBox (I × I) R where
  toFun F := Matrix.of fun p q => F p.1 p.2 q.1 q.2
  invFun F := fun i j k l => F (i,j) (k,l)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype I] [DecidableEq I] in
theorem split (X Y : PairBox I R) : flatten (outer X Y) = X ⊗ₖ Y := rfl

def four (u v w t : Change I R) : FourBox I R ≃ₗ[R] FourBox I R :=
  flatten.trans ((hom (cross u v) (cross w t)).trans flatten.symm)

theorem separate (u v w t : Change I R) (X Y : PairBox I R) :
    four u v w t (outer X Y) = outer (hom u w X) (hom v t Y) := by
  apply flatten.injective
  rw [four,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply,split,split,value,value,value]
  simp only [cross,Matrix.mul_kronecker_mul]

end Change

end
end KSCov