import KSFullReturned

namespace KSGram
open KSClifford Finset
open scoped Matrix
noncomputable section
variable {N : Type*} [Fintype N] [DecidableEq N]

abbrev Op (N : Type*) [Fintype N] [DecidableEq N] := Module.End ℝ (Mat ℝ N)

def inner (X Y : Mat ℝ N) := (Xᵀ * Y).trace

def atom (i j : N) : Mat ℝ N :=
  Matrix.single i j 1 - Matrix.single j i 1

def conjugate (A : Mat ℝ N) : Op N where
  toFun X := A * X * Aᵀ
  map_add' := by intro X Y; rw [mul_add,add_mul]
  map_smul' := by intro r X; rw [mul_smul_comm,smul_mul_assoc,RingHom.id_apply]

omit [DecidableEq N] in
theorem innerApply (X Y : Mat ℝ N) :
    inner X Y = ∑ i, ∑ j, X i j * Y i j := by
  rw [inner,Matrix.trace]
  simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
  exact sum_comm

omit [DecidableEq N] in
theorem innerComm (X Y : Mat ℝ N) : inner X Y = inner Y X := by
  rw [innerApply,innerApply]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq N] in
theorem innerScale (X Y : Mat ℝ N) (a : ℝ) : inner X (a • Y) = a * inner X Y := by
  rw [inner,mul_smul_comm,Matrix.trace_smul,smul_eq_mul,inner]

omit [DecidableEq N] in
theorem innerAdd (X Y Z : Mat ℝ N) : inner X (Y+Z) = inner X Y + inner X Z := by
  rw [inner,mul_add,Matrix.trace_add,inner,inner]

omit [Fintype N] in
theorem skewAtom (i j : N) : (atom i j)ᵀ = -(atom i j) := by
  rw [atom,Matrix.transpose_sub,Matrix.transpose_single,Matrix.transpose_single,neg_sub]

theorem innerAtom (i j : N) (Y : Mat ℝ N) (h : Yᵀ = -Y) :
    inner (atom i j) Y = 2 * Y i j := by
  rw [innerApply,atom]
  simp only [Matrix.sub_apply,sub_mul,sum_sub_distrib,Matrix.single_apply]
  have p : Y j i = - Y i j := congrFun (congrFun h i) j
  simp [ite_mul,ite_and,p,two_mul]

theorem conAtom (A : Mat ℝ N) (a b c d : N) :
    conjugate A (atom c d) a b = A a c * A b d - A a d * A b c := by
  change (A * atom c d * Aᵀ) a b = _
  rw [atom]
  simp [mul_sub,sub_mul,Matrix.mul_apply,Matrix.single_apply,ite_and,mul_ite,ite_mul]

theorem conAct (A X : Mat ℝ N) : conjugate A X = A * X * Aᵀ := rfl

theorem compose (A B X : Mat ℝ N) :
    conjugate A (conjugate B X) = conjugate (A*B) X := by
  simp only [conAct,Matrix.transpose_mul,Matrix.mul_assoc]

theorem dropSign (A : Mat ℝ N) : conjugate (-A) = conjugate A := by
  apply LinearMap.ext
  intro X
  rw [conAct,conAct,Matrix.transpose_neg,neg_mul,neg_mul,mul_neg,neg_neg]

theorem conIdentity (X : Mat ℝ N) : conjugate 1 X = X := by simp [conAct]

theorem conSkew (A X : Mat ℝ N) (h : Xᵀ = -X) :
    (conjugate A X)ᵀ = -conjugate A X := by
  simp only [conAct,Matrix.transpose_mul,Matrix.transpose_transpose,h,mul_neg,neg_mul,Matrix.mul_assoc]

theorem conSymmetric (A : Mat ℝ N) (h : Aᵀ = -A) (X Y : Mat ℝ N) :
    inner (conjugate A X) Y = inner X (conjugate A Y) := by
  rw [inner,inner,conAct,conAct,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_mul,
    Matrix.mul_assoc,Matrix.trace_mul_comm A]
  simp only [h,neg_mul,mul_neg,Matrix.mul_assoc]

end
end KSGram
