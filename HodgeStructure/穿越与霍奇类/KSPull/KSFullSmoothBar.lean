import KSFullSmoothRegular

namespace KSSmooth
open Complex KSSeed
open scoped Matrix ContDiff
noncomputable section

def anti (A : Pair → R2) (x u : Pair) := diff A x u + I • diff A x (I • u)

theorem diffAdd (A : Pair → R2) (x u v : Pair) :
    diff A x (u+v) = diff A x u + diff A x v := by
  ext i j
  simp [diff]

theorem diffI (A : Pair → R2) (x u : Pair) :
    anti A x (I • u) = -I • anti A x u := by
  rw [anti,anti,smul_smul,I_mul_I,neg_one_smul,
    show diff A x (-u) = -diff A x u by ext i j;simp [diff],
    smul_neg,smul_add,smul_smul,neg_mul,I_mul_I,neg_neg,one_smul,neg_smul]
  abel

theorem diffTranslate {A : Pair → R2} (x v w : Pair) :
    diff (fun z => A (z+w)) x v = diff A (x+w) v := by
  ext i j
  simp only [diff,Matrix.of_apply]
  rw [fderiv_comp_add_right (f:=fun z => A z i j) w]

theorem diffMul {A B : Pair → R2} (h : regular A) (k : regular B) (x v : Pair) :
    diff (fun z => A z*B z) x v = A x*diff B x v + diff A x v*B x := by
  ext i j
  let a := fun i j z => A z i j
  let b := fun i j z => B z i j
  have p (i j r) := ((h i r).differentiable (by simp) x).mul
        ((k r j).differentiable (by simp) x)
  simp only [diff,Matrix.of_apply,Matrix.mul_apply,Matrix.add_apply,Fin.sum_univ_two]
  change fderiv ℝ (a i 0*b 0 j+a i 1*b 1 j) x v = _
  rw [fderiv_add (p _ _ _) (p _ _ _),
    fderiv_mul ((h i 0).differentiable (by simp) x) ((k 0 j).differentiable (by simp) x),
    fderiv_mul ((h i 1).differentiable (by simp) x) ((k 1 j).differentiable (by simp) x)]
  simp
  ring

theorem antiMul {A B : Pair → R2} (h : regular A) (k : regular B) (x v : Pair) :
    anti (fun z => A z*B z) x v = A x*anti B x v + anti A x v*B x := by
  rw [anti,anti,anti,diffMul h k,diffMul h k,smul_add,mul_add,add_mul,mul_smul_comm,
    smul_mul_assoc]
  abel

theorem antiTranslate {A : Pair → R2} (x v w : Pair) :
    anti (fun z => A (z+w)) x v = anti A (x+w) v := by
  rw [anti,anti,diffTranslate,diffTranslate]

theorem analytic.antiZero {A : Pair → R2} (h : analytic A) (x v : Pair) :
    anti A x v = 0 := by
  ext i j
  let f := fun z => A z i j
  have d := (((h i j).differentiable (by simp) x).hasFDerivAt.restrictScalars ℝ).fderiv
  change fderiv ℝ f x v + I*fderiv ℝ f x (I • v) = 0
  rw [show fderiv ℝ f x = _ from d]
  simp [←mul_assoc]

theorem antiSmooth {A : Pair → R2} (h : regular A) (v : Pair) :
    regular (fun z => anti A z v) :=
  (h.derivative v).add ((h.derivative (I • v)).scale I)

end
end KSSmooth