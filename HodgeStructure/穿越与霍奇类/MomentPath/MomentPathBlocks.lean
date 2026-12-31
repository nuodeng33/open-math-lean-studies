import MomentPathWitness
import Mathlib.Algebra.Order.Star.Real

noncomputable section
open Matrix
namespace MomentPath
variable {n q : ℕ}

variable {P : Type*} [Fintype P] [DecidableEq P] (label : Fin n → P)

def constantBlocks (c : P → ℝ) : Sq ℝ n :=
  Matrix.of fun i j => if label i = label j then c (label i) else 0

def indicator : Matrix (Fin n) P ℝ :=
  Matrix.of fun i p => if label i = p then 1 else 0

theorem full_blocks (c : P → ℝ) :
    constantBlocks label c = indicator label * diagonal c * (indicator label)ᵀ := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (label i)]
  · simp [mul_diagonal,constantBlocks,indicator,eq_comm]
  · intro p _ hp
    rw [mul_diagonal]
    simp [indicator, Ne.symm hp]
  · simp

theorem blocks_nonneg {c : P → ℝ} (hc : ∀ p, 0 ≤ c p) :
    (constantBlocks label c).PosSemidef := by
  rw [full_blocks, ← conjTranspose_eq_transpose_of_trivial]
  exact (PosSemidef.diagonal (d:=c) hc).mul_mul_conjTranspose_same _

def metric (w : P → ℝ) : Sq ℝ n := diagonal (w ∘ label)

omit [Fintype P] in
theorem weighted_blocks (w c : P → ℝ) (d : Fin n → ℝ) (t : ℝ) :
    metric label w * line d (constantBlocks label c) t =
      diagonal (fun i => w (label i) * d i) +
        constantBlocks label (fun p => w p * (t * c p)) := by
  ext i j
  rw [metric,diagonal_mul]
  by_cases e : i = j
  · subst j
    simp [line,constantBlocks,mul_add]
  · simp [line,constantBlocks,e,mul_ite]

omit [Fintype P] [DecidableEq P] in
theorem metric_pos {w : P → ℝ} (hw : ∀ p, 0 < w p) :
    (metric label w).PosDef := PosDef.diagonal fun i => hw (label i)

theorem weighted_pos {w c : P → ℝ} {d : Fin n → ℝ} {t : ℝ}
    (hw : ∀ p, 0 < w p) (hc : ∀ p, 0 ≤ c p) (hd : ∀ i, 0 < d i) (ht : 0 ≤ t) :
    (metric label w * line d (constantBlocks label c) t).PosDef := by
  rw [weighted_blocks]
  exact (PosDef.diagonal fun i => mul_pos (hw (label i)) (hd i)).add_posSemidef
    (blocks_nonneg label fun p => mul_nonneg (hw p).le (mul_nonneg ht (hc p)))

end MomentPath
