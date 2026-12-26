module

public import TensorFrontiers.TR19.Odd.Pencil

/-!
# Sharp matrix pencils by two-dimensional blocks

Adjoin a complex multiplication block in each induction step. A single
remaining row uses two independent columns when available and one column
in the odd square case.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TensorFrontiers.TR19.Pencil

open scoped Matrix

variable {p q : ℕ}

private def block (r s : ℝ) (A : Matrix (Fin p) (Fin q) ℝ) :
    Matrix (Fin (p + 2)) (Fin (q + 2)) ℝ :=
  Matrix.of (Matrix.vecCons (Matrix.vecCons r (Matrix.vecCons s 0))
    (Matrix.vecCons (Matrix.vecCons (-s) (Matrix.vecCons r 0))
      (fun i => Matrix.vecCons 0 (Matrix.vecCons 0 (A i)))))

private theorem block_combo (a b : ℝ) (A B : Matrix (Fin p) (Fin q) ℝ) :
    a • block 1 0 A + b • block 0 1 B = block a b (a • A + b • B) := by
  ext i j
  revert i j
  simp [Fin.forall_fin_succ, block]

private theorem block_sq (r s : ℝ) (A : Matrix (Fin p) (Fin q) ℝ) :
    matSq (block r s A) = 2 * (r ^ 2 + s ^ 2) + matSq A := by
  simp [matSq, vecSq, block, Fin.sum_univ_succ]
  ring

private theorem block_vec (r s : ℝ) (A : Matrix (Fin p) (Fin q) ℝ)
    (x : Fin (p + 2) → ℝ) :
    vecSq (x ᵥ* block r s A) =
      (r ^ 2 + s ^ 2) * (x 0 ^ 2 + x (Fin.succ 0) ^ 2) +
        vecSq ((fun i : Fin p => x i.succ.succ) ᵥ* A) := by
  simp [vecSq, Matrix.vecMul, dotProduct, block, Fin.sum_univ_succ]
  ring

private theorem bound_block {r s : ℝ} (hrs : r ^ 2 + s ^ 2 = 1)
    {A : Matrix (Fin p) (Fin q) ℝ} (h : Bound A 1) : Bound (block r s A) 1 := by
  intro x
  rw [block_vec, hrs, one_mul, one_mul]
  have hx := h (fun i : Fin p => x i.succ.succ)
  rw [one_mul] at hx
  apply le_trans (add_le_add (le_refl _) hx)
  simp [vecSq, Fin.sum_univ_succ, add_assoc]

private theorem capacity_step (p q : ℕ) :
    capacity (p + 2) (q + 2) = 4 + capacity p q := by
  simp [capacity, Nat.odd_add]
  split <;> ring

private def HasBlocks (p q : ℕ) : Prop :=
  ∃ A B : Matrix (Fin p) (Fin q) ℝ, matSq A + matSq B = capacity p q ∧
    ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → Bound (a • A + b • B) 1

private theorem blocks_zero (q : ℕ) : HasBlocks 0 q := by
  refine ⟨0, 0, ?_, ?_⟩
  · simp [matSq, capacity]
  · intro a b _ x
    simp [vecSq]

private theorem blocks_one : HasBlocks 1 1 := by
  refine ⟨Matrix.of (fun _ _ => 1), 0, ?_, ?_⟩
  · norm_num [matSq, vecSq, capacity]
  · intro a b hab x
    simp [vecSq, Matrix.vecMul, dotProduct]
    nlinarith [mul_nonneg (sq_nonneg (x 0)) (sq_nonneg b),
      congrArg (fun r => (x 0) ^ 2 * r) hab]

private theorem blocks_rect (q : ℕ) : HasBlocks 1 (q + 2) := by
  let A : Matrix (Fin 1) (Fin (q + 2)) ℝ :=
    Matrix.of fun _ => Matrix.vecCons 1 (Matrix.vecCons 0 0)
  let B : Matrix (Fin 1) (Fin (q + 2)) ℝ :=
    Matrix.of fun _ => Matrix.vecCons 0 (Matrix.vecCons 1 0)
  refine ⟨A, B, ?_, ?_⟩
  · have h : 1 ≠ q + 2 := by omega
    norm_num [matSq, vecSq, capacity, h, A, B, Fin.sum_univ_succ]
  · intro a b hab x
    simp [vecSq, Matrix.vecMul, dotProduct, A, B, Fin.sum_univ_succ, mul_pow,
      ← mul_add, hab]

private theorem blocks_step (h : HasBlocks p q) : HasBlocks (p + 2) (q + 2) := by
  obtain ⟨A,B,hsq,hbound⟩ := h
  refine ⟨block 1 0 A, block 0 1 B, ?_, ?_⟩
  · rw [block_sq, block_sq, capacity_step, ← hsq]
    ring
  · intro a b hab
    rw [block_combo]
    exact bound_block hab (hbound a b hab)

private theorem hasBlocks : ∀ p q : ℕ, p ≤ q → HasBlocks p q
  | 0, q, _ => blocks_zero q
  | 1, 0, h => by omega
  | 1, 1, _ => blocks_one
  | 1, q + 2, _ => blocks_rect q
  | p + 2, 0, h => by omega
  | p + 2, 1, h => by omega
  | p + 2, q + 2, h => blocks_step (hasBlocks p q (by omega))

/-- A pencil attaining the uniform capacity for `p ≤ q`. -/
theorem exists_blocks (hpq : p ≤ q) :
    ∃ A B : Matrix (Fin p) (Fin q) ℝ, matSq A + matSq B = capacity p q ∧
      ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → Bound (a • A + b • B) 1 :=
  hasBlocks p q hpq

end TensorFrontiers.TR19.Pencil
