import TraversalArithmetic.Incidence
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith

namespace TraversalArithmetic

open Finset Matrix

variable {C R : Type*} [Fintype C]

theorem norm_nonneg (x : C → ℤ) : 0 ≤ x ⬝ᵥ x :=
  sum_nonneg (fun _ _ => mul_self_nonneg _)

theorem norm_zero {x : C → ℤ} (h : x ⬝ᵥ x = 0) : x = 0 := by
  funext i
  have h₀ : x i * x i ≤ x ⬝ᵥ x := single_le_sum (f:=fun j => x j * x j)
    (fun _ _ => mul_self_nonneg _) (mem_univ i)
  have he : x i * x i = 0 := le_antisymm (h₀.trans h.le) (mul_self_nonneg _)
  exact mul_self_eq_zero.mp he

def reject (x y : C → ℤ) : C → ℤ := (x ⬝ᵥ x) • y - (y ⬝ᵥ x) • x

theorem reject_orthogonal (x y : C → ℤ) : reject x y ⬝ᵥ x = 0 := by
  rw [reject,sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
  ring

theorem reject_le (x y : C → ℤ) :
    reject x y ⬝ᵥ reject x y ≤ (x ⬝ᵥ x)^2 * (y ⬝ᵥ y) := by
  have hx := mul_nonneg (norm_nonneg x) (sq_nonneg (y ⬝ᵥ x))
  simp only [reject,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,dotProduct_comm x y]
  linarith

def down {k : ℕ} (M : Matrix (Fin k ⊕ Unit) C ℤ) : Matrix (Fin k) C ℤ :=
  Matrix.of fun i => reject (M (.inr ())) (M (.inl i))

def op {k : ℕ} (M : Matrix (Fin k ⊕ Unit) C ℤ) :
    Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℤ :=
  Matrix.fromBlocks ((M (.inr ()) ⬝ᵥ M (.inr ())) • (1 : Matrix (Fin k) (Fin k) ℤ))
    (Matrix.of fun (i : Fin k) (_ : Unit) => -(M (.inl i) ⬝ᵥ M (.inr ()))) 0 1

theorem op_det {k : ℕ} (M : Matrix (Fin k ⊕ Unit) C ℤ) :
    (op M).det = (M (.inr ()) ⬝ᵥ M (.inr ()))^k := by
  rw [op,det_fromBlocks_zero₂₁,det_smul]
  simp

theorem op_left {k : ℕ} (M : Matrix (Fin k ⊕ Unit) C ℤ) (i : Fin k) :
    (op M * M) (.inl i) = down M i := by
  funext j
  simp only [op,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, Matrix.one_apply]
  simp [mul_ite,ite_mul,reject,down,sub_eq_add_neg]

theorem op_right {k : ℕ} (M : Matrix (Fin k ⊕ Unit) C ℤ) :
    (op M * M) (.inr ()) = M (.inr ()) := by
  funext j
  simp [op,Matrix.mul_apply,Fintype.sum_sum_type]

theorem gram_entry (M : Matrix R C ℤ) (i j : R) :
    (M * Mᵀ) i j = M i ⬝ᵥ M j := rfl

theorem gram_blocks {k : ℕ} (M : Matrix (Fin k ⊕ Unit) C ℤ) :
    (op M * M) * (op M * M)ᵀ =
    Matrix.fromBlocks (down M * (down M)ᵀ) 0 0
       (Matrix.of fun (_ _ : Unit) => M (.inr ()) ⬝ᵥ M (.inr ())) := by
  ext i j
  rw [gram_entry]
  rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩
  · rw [op_left,op_left]; rfl
  · rw [op_left,op_right]
    exact reject_orthogonal _ _
  · rw [op_left,op_right,dotProduct_comm]
    exact reject_orthogonal _ _
  · rw [op_right]; rfl

theorem op_value {k : ℕ} (M : Matrix (Fin k ⊕ Unit) C ℤ) :
    ((M (.inr ()) ⬝ᵥ M (.inr ()))^2)^k * (M * Mᵀ).det =
        (down M * (down M)ᵀ).det * (M (.inr ()) ⬝ᵥ M (.inr ())) := by
  have hz := congrArg Matrix.det (gram_blocks M)
  rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (op M) M,
     Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,op_det,det_fromBlocks_zero₂₁,
     Matrix.det_unique (n:=Unit),Matrix.of_apply] at hz
  rw [← hz]
  ring

theorem gram_step {k : ℕ} (M : Matrix (Fin k ⊕ Unit) C ℤ)
    (ih : (down M * (down M)ᵀ).det ≤ ∏ i, down M i ⬝ᵥ down M i) :
    (M * Mᵀ).det ≤ ∏ i, M i ⬝ᵥ M i := by
  let d := M (.inr ()) ⬝ᵥ M (.inr ())
  have hd : 0 ≤ d := norm_nonneg _
  rcases hd.eq_or_lt with h | h
  · have he : M (.inr ()) = 0 := norm_zero h.symm
    have hz : (M * Mᵀ).det = 0 := Matrix.det_eq_zero_of_row_eq_zero (.inr ()) (by
      intro i; rw [gram_entry,he]; simp)
    rw [hz]
    exact prod_nonneg (fun _ _ => norm_nonneg _)
  have hscale : 0 < (d^2)^k := pow_pos (pow_pos h _) _
  apply (mul_le_mul_iff_right₀ hscale).mp
  rw [op_value,Fintype.prod_sum_type,Fintype.prod_unique (ι:=Unit),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hd
  refine ih.trans ?_
  have hbound :
      ∏ i, down M i ⬝ᵥ down M i ≤ ∏ i : Fin k, d^2 * (M (.inl i) ⬝ᵥ M (.inl i)) := by
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    exact fun _ _ => reject_le _ _
  simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using hbound

theorem gram_bound (k : ℕ) (M : Matrix (Fin k) C ℤ) :
    (M * Mᵀ).det ≤ ∏ i, M i ⬝ᵥ M i := by
  induction k with
  | zero => simp
  | succ k ih =>
    let e : Fin k ⊕ Unit ≃ Fin (k+1) := Fintype.equivOfCardEq (by simp)
    let N := M.submatrix (⇑e) id
    have hg := gram_step N (ih (down N))
    have e₁ : N * Nᵀ = Matrix.reindex e.symm e.symm (M*Mᵀ) := by
      ext i j
      rfl
    have e₂ : (∏ i, N i ⬝ᵥ N i) = ∏ i, M i ⬝ᵥ M i := Fintype.prod_equiv e _ _ (by intros; rfl)
    rwa [e₁, Matrix.det_reindex_self,e₂] at hg

theorem hadamard {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) :
    M.det^2 ≤ ∏ i, ∑ j, M i j ^ 2 := by
  have h := gram_bound k M
  rw [Matrix.det_mul,Matrix.det_transpose] at h
  simpa only [dotProduct,pow_two] using h

end TraversalArithmetic
