import KSFullThetaLift

namespace KSSeed
open Complex
open scoped Matrix
noncomputable section

abbrev Gaussian := ℤ × ℤ
def toC (a : Gaussian) : ℂ := a.1 + a.2 * I

def act (c : Gaussian) : Gaussian →+ Gaussian where
  toFun p := (c.1*p.1-c.2*p.2,c.1*p.2+c.2*p.1)
  map_zero' := by simp
  map_add' := by intro a b; ext <;> simp <;> ring

theorem actVal (c p : Gaussian) : toC (act c p) = toC c * toC p := by
  apply Complex.ext <;> simp [act,toC,Complex.mul_re,Complex.mul_im]

theorem actProduct (c p : Gaussian) :
    act c (act (c.1,-c.2) p) = (c.1^2+c.2^2) • p := by
  ext <;> simp [act,zsmul_eq_mul] <;> ring

def shear (c : ℂ) (h : c ≠ 0) : Pair ≃L[ℂ] Pair :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun p := (c*p.1,c*p.1+p.2)
    invFun p := (p.1/c,p.2-p.1)
    map_add' := by intro p q; ext <;> simp <;> ring
    map_smul' := by
      intro r p
      apply Prod.ext <;> simp <;> ring
    left_inv := by intro x; simp [mul_div_cancel_left₀ _ h]
    right_inv := by intro x; simp [mul_div_cancel₀ _ h] }

def integerShear (c : Gaussian) : Period →+ Period where
  toFun p := (act c p.1,act c p.1+p.2)
  map_zero' := by simp
  map_add' := by intro a b; simp; abel

def change (c : Gaussian) (h : toC c ≠ 0) (n : ℕ) (p : 0 < n)
    (q : (n:ℤ)=c.1^2+c.2^2) : LatticeMap where
  matrix := shear (toC c) h
  indices := integerShear c
  preserves := by
    intro a
    change (toC c * toC a.1,toC c * toC a.1+toC a.2) =
      (toC (act c a.1),toC (act c a.1+a.2))
    rw [←actVal]
    simp [toC]
    ring
  cofinite := by
    refine ⟨n,p,fun a => ⟨(act (c.1,-c.2) a.1,n • (a.2-a.1)),?_⟩⟩
    change (act c (act (c.1,-c.2) a.1),act c (act (c.1,-c.2) a.1)+n • (a.2-a.1)) =
      (n • a.1,n • a.2)
    rw [actProduct,←q,natCast_zsmul,smul_sub,add_sub_cancel]

def signB : Bool → ℂ := fun j => if j then I else 1
def initial : Bool → Gaussian := fun j => if j then (0,-1) else (1,0)
def middle : Bool → Gaussian := fun j => if j then (1,-1) else (1,1)

def before (j : Bool) : LatticeMap :=
  change (initial j) (by cases j <;> simp [toC,initial]) 1 (by decide) (by cases j <;> decide)
def mid (j : Bool) : LatticeMap :=
  change (middle j) (by intro e; have k := congrArg Complex.re e; cases j <;> simp [middle,toC] at k) 2 (by decide)
    (by cases j <;> decide)

end
end KSSeed
