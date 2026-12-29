module

public import LogRank.RootSelectScalar

/-! Weighted square-root distances in the two eigenbases, including the kernel. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootSelect

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open StatePick Real BinaryGrowth Angle RootPrice
variable {t c s ε δ l : ℝ}

variable [Fintype I] {M N : Matrix I I ℝ}
variable (V : StatePick.View M) (W : StatePick.View N)

def level := budget (roots V)

def axis : Matrix I I ℝ := diagonal (fun i => (√(roots V i))⁻¹) * V.Oᵀ

def weight : Matrix I I ℝ := V.O * diagonal (fun i => (roots V i)⁻¹) * V.Oᵀ

def gap := mass (axis V * (W.rt-V.rt))

theorem axis_sq : (axis V)ᵀ * axis V = weight V := by
  rw [axis,weight,transpose_mul,transpose_transpose,diagonal_transpose,
    Matrix.mul_assoc,← Matrix.mul_assoc (diagonal _),diagonal_mul_diagonal]
  simp_rw [← mul_inv,Real.mul_self_sqrt (roots_nn V _)]
  rw [Matrix.mul_assoc]

theorem price_trace :
    (weight V * N).trace = ∑ i, ∑ j, V.joint W i j * ((roots V i)⁻¹ * W.d j) := by
  conv => lhs; arg 1; rhs; rw [W.eq]
  exact V.pair W _ _

theorem charge : (weight V * M).trace = level V := by
  have hv : weight V * M = rebuild V.O (fun i => (roots V i)⁻¹ * V.d i) := by
    conv => lhs; rhs; rw [V.eq]
    exact build_prod V.right _ _
  rw [hv,rebuild,Matrix.trace_mul_comm,← Matrix.mul_assoc,V.right,Matrix.one_mul,
    trace_diagonal,level,RootPrice.budget]
  apply sum_congr rfl
  intro i _
  rw [← cube V i]
  by_cases h : roots V i = 0
  · simp [h]
  field_simp

theorem shifted :
    axis V * (W.rt-V.rt) * W.O =
      diagonal (fun i => (√(roots V i))⁻¹) *
        ((V.Oᵀ*W.O) * diagonal (fun j => √(W.d j))
          - diagonal (fun i => √(V.d i)) * (V.Oᵀ*W.O)) := by
  simp only [axis,View.rt,rebuild,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,
    W.right,Matrix.mul_one]
  rw [← Matrix.mul_assoc V.Oᵀ V.O,V.right,Matrix.one_mul]

theorem gap_eq :
    gap V W = ∑ i, ∑ j, V.joint W i j * ((roots V i)⁻¹ * (√(W.d j)-√(V.d i))^2) := by
  have he (B : Matrix I I ℝ) : mass B = mass (B*W.O) := by
    simp only [mass,transpose_mul,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W.O,W.left,Matrix.one_mul]
  rw [gap,he,shifted,mass_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [diagonal_mul,Matrix.sub_apply,mul_diagonal,diagonal_mul,View.joint,mul_pow,
    inv_pow,Real.sq_sqrt (roots_nn V i)]
  ring

end LogRank.RootSelect
