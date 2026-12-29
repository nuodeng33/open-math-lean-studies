module

public import LogRank.SlotSmoothOperator

/-! Mixed eigenbases give an explicit solution whose mean error can be
estimated from the scalar tangent, without inverse covariance bounds. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotSmooth

open Finset Matrix Angle StatePick BinaryGrowth Real
open scoped Classical
variable {I : Type} [Fintype I] {M : ℝ} {A B : Matrix I I ℝ}
variable (P : View A) (Q : View B)

def turn (C : Matrix I I ℝ) := P.Oᵀ * C * Q.O

private theorem undo (C : Matrix I I ℝ) : P.O * turn P Q C * Q.Oᵀ = C := by
  rw [turn,← Matrix.mul_assoc,← Matrix.mul_assoc,P.left,Matrix.one_mul,Matrix.mul_assoc,
    Q.left,Matrix.mul_one]

private theorem turn_inj : Function.Injective (turn P Q) := by
  intro C D h
  rw [← undo P Q C,h,undo]

private theorem turn_mass (C : Matrix I I ℝ) : mass (turn P Q C) = mass C := by
  rw [turn,mass,transpose_mul,transpose_mul,transpose_transpose,
    Matrix.mul_assoc,← Matrix.mul_assoc Q.O,Q.left,Matrix.one_mul,
    ← Matrix.mul_assoc,trace_mul_comm _ P.O,← Matrix.mul_assoc,← Matrix.mul_assoc,
    P.left,Matrix.one_mul,mass]

private theorem turn_left (C : Matrix I I ℝ) :
    turn P Q (A*C) = diagonal P.d * turn P Q C := by
  have h : P.Oᵀ * A = diagonal P.d * P.Oᵀ := by
    conv => lhs; rhs; rw [P.eq]
    rw [rebuild,← Matrix.mul_assoc,← Matrix.mul_assoc,P.right,Matrix.one_mul]
  rw [turn,← Matrix.mul_assoc,h,turn]
  simp only [Matrix.mul_assoc]

private theorem turn_right (C : Matrix I I ℝ) :
    turn P Q (C*B) = turn P Q C * diagonal Q.d := by
  have h : B * Q.O = Q.O * diagonal Q.d := by
    conv => lhs; lhs; rw [Q.eq]
    rw [rebuild,Matrix.mul_assoc _ Q.Oᵀ,Q.right,Matrix.mul_one]
  rw [turn,Matrix.mul_assoc,Matrix.mul_assoc,h,turn]
  simp only [Matrix.mul_assoc]

private theorem turn_root :
    turn P Q P.rt = diagonal (fun i => √(P.d i)) * (P.Oᵀ*Q.O) := by
  rw [turn,View.rt,rebuild,← Matrix.mul_assoc,← Matrix.mul_assoc,P.right,Matrix.one_mul,
    Matrix.mul_assoc]

def frame (M : ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => coeff M (P.d i) (Q.d j) * (P.Oᵀ*Q.O) i j

def model (M : ℝ) := P.O * frame P Q M * Q.Oᵀ

def smooth (M : ℝ) := model P Q M * Q.rt

private theorem turn_model : turn P Q (model P Q M) = frame P Q M := by
  rw [turn,model,← Matrix.mul_assoc,← Matrix.mul_assoc,P.right,Matrix.one_mul,
    Matrix.mul_assoc,Q.right,Matrix.mul_one]

private theorem equation (hp : 0 < M) :
    A * model P Q M + M • (model P Q M * B) = M • P.rt := by
  apply turn_inj P Q
  have ha (C D : Matrix I I ℝ) :
      turn P Q (C + M • D) = turn P Q C + M • turn P Q D := by
    rw [turn,Matrix.mul_add,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,turn,turn]
  have hb : turn P Q (M • P.rt) = M • turn P Q P.rt := by
    rw [turn,Matrix.mul_smul,Matrix.smul_mul,turn]
  rw [ha,hb,turn_left,turn_right,turn_model,turn_root]
  ext i j
  simp only [Matrix.add_apply,diagonal_mul,Matrix.smul_apply,smul_eq_mul,mul_diagonal,
    frame,Matrix.of_apply]
  linear_combination ((P.Oᵀ*Q.O) i j) * coeff_eq hp (P.nn i) (Q.nn j)

theorem smooth_control [DecidableEq I] (hp : 0 < M) :
    (M • (1 : Matrix I I ℝ) - (smooth P Q M)ᵀ * smooth P Q M).PosSemidef := by
  apply control hp P.rt_symm Q.rt_symm (show smooth P Q M = model P Q M * Q.rt from rfl)
  have he := congrArg (fun C : Matrix I I ℝ => C * Q.rt) (equation P Q hp)
  change (A * model P Q M + M • (model P Q M * B)) * Q.rt = (M • P.rt) * Q.rt at he
  rw [Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul] at he
  rw [smooth,← Matrix.mul_assoc P.rt,P.rt_sq,← he]
  conv => rhs; arg 2; arg 2; lhs; rhs; rw [← Q.rt_sq]
  simp only [Matrix.mul_assoc]

theorem smooth_mass :
    mass (P.rt - smooth P Q M * Q.rt) =
      ∑ i, ∑ j, P.joint Q i j * (√(P.d i) - coeff M (P.d i) (Q.d j) * Q.d j)^2 := by
  have hs (C D : Matrix I I ℝ) : turn P Q (C-D) = turn P Q C - turn P Q D := by
    simp only [turn,Matrix.mul_sub,Matrix.sub_mul]
  rw [← turn_mass P Q,smooth,Matrix.mul_assoc,Q.rt_sq,hs,turn_root,turn_right,
    turn_model,mass_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Matrix.sub_apply,diagonal_mul,mul_diagonal,frame,Matrix.of_apply,View.joint]
  ring

end LogRank.SlotSmooth
