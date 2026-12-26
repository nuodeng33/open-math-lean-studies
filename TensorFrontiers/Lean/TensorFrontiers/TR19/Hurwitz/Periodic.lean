module

public import TensorFrontiers.TR19.Hurwitz.Isometry
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Data.Matrix.Block

/-!
# A composition rule for orthogonal multiplications

Given pencils of types `[k,q,q]` and `[l,r,r]`, let `X = A ⊗ I` and `Y = I ⊗ B`.
They commute because they act in distinct factors. The block matrix with rows
`(X,Y)` and `(-Yᵀ,Xᵀ)` supplies an orthogonal multiplication of type
`[k+l,2qr,2qr]`. In particular a full octonion block adds eight directions
while multiplying the matrix size by sixteen.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TensorFrontiers.TR19

open Pencil Square
open scoped Matrix Kronecker

variable {k l q r : ℕ}

namespace Hurwitz

/-- Convert a pencil on a finite coordinate set to the standard index convention. -/
theorem of_reindexed {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin q)
    (f : (Fin k → ℝ) →ₗ[ℝ] Matrix ι ι ℝ)
    (h : ∀ x, f x * (f x)ᵀ = vecSq x • (1 : Matrix ι ι ℝ)) :
    OrthMul k q := by
  let E := Matrix.reindexAlgEquiv ℝ ℝ e
  apply of_linear (E.toLinearMap.comp f)
  intro x
  change E (f x) * (E (f x))ᵀ = _
  have ht : (E (f x))ᵀ = E (f x)ᵀ := by rfl
  rw [ht, ← map_mul, h, map_smul, map_one]

theorem gram_left (r : ℕ) {A : Matrix (Fin q) (Fin q) ℝ} {s : ℝ}
    (h : A * Aᵀ = s • (1 : Matrix (Fin q) (Fin q) ℝ)) :
    (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)) * (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ))ᵀ =
      s • (1 : Matrix (Fin q × Fin r) (Fin q × Fin r) ℝ) := by
  rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one, ← Matrix.mul_kronecker_mul,
    h, one_mul, Matrix.smul_kronecker, Matrix.one_kronecker_one]

theorem gram_right (q : ℕ) {B : Matrix (Fin r) (Fin r) ℝ} {t : ℝ}
    (h : B * Bᵀ = t • (1 : Matrix (Fin r) (Fin r) ℝ)) :
    ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ B) * ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ B)ᵀ =
      t • (1 : Matrix (Fin q × Fin r) (Fin q × Fin r) ℝ) := by
  rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one, ← Matrix.mul_kronecker_mul,
    h, one_mul, Matrix.kronecker_smul, Matrix.one_kronecker_one]

private def block {ι : Type} (X Y : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks X Y (-Yᵀ) Xᵀ

private theorem gram_block {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : Matrix ι ι ℝ}
    {s t : ℝ} (hX : X * Xᵀ = s • (1 : Matrix ι ι ℝ))
    (hY : Y * Yᵀ = t • (1 : Matrix ι ι ℝ)) (hX' : Xᵀ * X = s • (1 : Matrix ι ι ℝ))
    (hY' : Yᵀ * Y = t • (1 : Matrix ι ι ℝ)) (hcomm : X * Y = Y * X) :
    block X Y * (block X Y)ᵀ = (s + t) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
  have hcomm' : Yᵀ * Xᵀ = Xᵀ * Yᵀ := by
    rw [← Matrix.transpose_mul, hcomm, Matrix.transpose_mul]
  unfold block
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_neg, Matrix.transpose_transpose,
    Matrix.transpose_transpose, Matrix.fromBlocks_multiply]
  rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    hX, hY, hX', hY', hcomm, hcomm', neg_add_cancel, neg_add_cancel,
    ← add_smul, ← add_smul, add_comm t]
  rw [← Matrix.fromBlocks_one (l := ι) (m := ι), Matrix.fromBlocks_smul, smul_zero]

private abbrev Doubled (q r : ℕ) := (Fin q × Fin r) ⊕ (Fin q × Fin r)

private def join (A : Matrix (Fin q) (Fin q) ℝ) (B : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Doubled q r) (Doubled q r) ℝ :=
  block (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)) ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ B)

private theorem gram_join {A : Matrix (Fin q) (Fin q) ℝ} {B : Matrix (Fin r) (Fin r) ℝ}
    {s t : ℝ} (ha : A * Aᵀ = s • (1 : Matrix (Fin q) (Fin q) ℝ))
    (hb : B * Bᵀ = t • (1 : Matrix (Fin r) (Fin r) ℝ)) :
    join A B * (join A B)ᵀ = (s + t) • (1 : Matrix (Doubled q r) (Doubled q r) ℝ) := by
  apply gram_block (gram_left r ha) (gram_right q hb)
  · simpa only [← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
      Matrix.transpose_transpose] using gram_left r
        (show Aᵀ * (Aᵀ)ᵀ = s • (1 : Matrix (Fin q) (Fin q) ℝ) by
          rw [Matrix.transpose_transpose]; exact gram_flip ha)
  · simpa only [← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
      Matrix.transpose_transpose] using gram_right q
        (show Bᵀ * (Bᵀ)ᵀ = t • (1 : Matrix (Fin r) (Fin r) ℝ) by
          rw [Matrix.transpose_transpose]; exact gram_flip hb)
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one, one_mul, mul_one]

private def left (k l : ℕ) (x : Fin (k + l) → ℝ) : Fin k → ℝ :=
  fun i => x (Fin.castAdd l i)

private def right (k l : ℕ) (x : Fin (k + l) → ℝ) : Fin l → ℝ :=
  fun i => x (Fin.natAdd k i)

private theorem split_sq (k l : ℕ) (x : Fin (k + l) → ℝ) :
    vecSq x = vecSq (left k l x) + vecSq (right k l x) := by
  unfold vecSq
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  rfl

private def joinLinear (A : Family k q) (B : Family l r) :
    (Fin (k + l) → ℝ) →ₗ[ℝ] Matrix (Doubled q r) (Doubled q r) ℝ where
  toFun x := join (combine A (left k l x)) (combine B (right k l x))
  map_add' x y := by
    have hl : left k l (x + y) = left k l x + left k l y := rfl
    have hr : right k l (x + y) = right k l x + right k l y := rfl
    simp only [hl, hr, combine_add, join, block, Matrix.add_kronecker, Matrix.kronecker_add,
      Matrix.transpose_add, neg_add, Matrix.fromBlocks_add]
  map_smul' c x := by
    have hl : left k l (c • x) = c • left k l x := rfl
    have hr : right k l (c • x) = c • right k l x := rfl
    simp only [hl, hr, combine_smul, join, block, Matrix.smul_kronecker, Matrix.kronecker_smul,
      Matrix.transpose_smul, Matrix.fromBlocks_smul, RingHom.id_apply, smul_neg]

theorem sum_rule (hA : OrthMul k q) (hB : OrthMul l r) : OrthMul (k + l) (q * r + q * r) := by
  obtain ⟨A,ha⟩ := hA
  obtain ⟨B,hb⟩ := hB
  let e : Doubled q r ≃ Fin (q * r + q * r) :=
    (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv
  apply of_reindexed e (joinLinear A B)
  intro x
  rw [split_sq k l x]
  exact gram_join (gram_of_norm (ha _)) (gram_of_norm (hb _))

private def repeatLinear (A : Family k q) (r : ℕ) :
    (Fin k → ℝ) →ₗ[ℝ] Matrix (Fin q × Fin r) (Fin q × Fin r) ℝ where
  toFun x := combine A x ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)
  map_add' _ _ := by rw [combine_add, Matrix.add_kronecker]
  map_smul' _ _ := by rw [combine_smul, Matrix.smul_kronecker]; rfl

theorem repeat_rule (h : OrthMul k q) (r : ℕ) : OrthMul k (q * r) := by
  obtain ⟨A,hA⟩ := h
  apply of_reindexed finProdFinEquiv (repeatLinear A r)
  exact fun x => gram_left r (gram_of_norm (hA x))

end Hurwitz

/-- The two pencils can be combined on two copies of the tensor-product space. -/
theorem OrthMul.compose (hA : OrthMul k q) (hB : OrthMul l r) :
    OrthMul (k + l) (2 * q * r) := by
  rw [mul_assoc, two_mul]
  exact Hurwitz.sum_rule hA hB

theorem OrthMul.multiple (h : OrthMul k q) (r : ℕ) : OrthMul k (q * r) :=
  Hurwitz.repeat_rule h r

end TensorFrontiers.TR19
