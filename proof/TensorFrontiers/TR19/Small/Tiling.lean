module

public import TensorFrontiers.TR19.Small.Blocks
public import TensorFrontiers.TR19.Small.Octonion
public import Mathlib.Data.Matrix.Block

/-!
# Rectangular tilings of a three-factor table

A common first input acts on mutually orthogonal blocks in the last two
coordinates. The squared output norms add, as do the squared Frobenius
norms. Complete blocks are followed by a single truncated block and, when
needed, extra zero columns.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open TensorFrontiers.TR19.Pencil
open scoped Matrix

namespace TensorFrontiers.TR19.Small

variable {a b c p q d m n : ℕ}

private def rectSum (A : Matrix (Fin b) (Fin c) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) :
    Matrix (Fin (b + p)) (Fin (c + q)) ℝ :=
  (Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

private theorem rectSum_sq (A : Matrix (Fin b) (Fin c) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) :
    matSq (rectSum A B) = matSq A + matSq B := by
  unfold matSq vecSq
  let e : Fin b ⊕ Fin p ≃ Fin (b + p) := finSumFinEquiv
  let f : Fin c ⊕ Fin q ≃ Fin (c + q) := finSumFinEquiv
  rw [← e.sum_comp, Fintype.sum_sum_type]
  simp_rw [← f.sum_comp, Fintype.sum_sum_type]
  simp [rectSum, e, f]

private theorem split_sq (x : Fin (b + p) → ℝ) :
    vecSq x = vecSq (fun i : Fin b => x (Fin.castAdd p i)) +
      vecSq (fun j : Fin p => x (Fin.natAdd b j)) := by
  unfold vecSq
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  rfl

private theorem rectSum_bound {A : Matrix (Fin b) (Fin c) ℝ} {B : Matrix (Fin p) (Fin q) ℝ}
    {t : ℝ} (ha : Bound A t) (hb : Bound B t) : Bound (rectSum A B) t := by
  intro y
  rw [rectSum, Matrix.submatrix_vecMul_equiv, Matrix.vecMul_fromBlocks, split_sq,
    split_sq y, mul_add]
  simp only [Equiv.symm_symm, Function.comp_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr, Matrix.vecMul_zero,
    add_zero, zero_add]
  exact add_le_add (ha _) (hb _)

private theorem rectSum_slice (A : Table a b c) (B : Table a p q) (x : Fin a → ℝ) :
    slice (fun i => rectSum (A i) (B i)) x = rectSum (slice A x) (slice B x) := by
  ext i j
  let e : Fin b ⊕ Fin p ≃ Fin (b + p) := finSumFinEquiv
  let f : Fin c ⊕ Fin q ≃ Fin (c + q) := finSumFinEquiv
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := f.surjective j
  cases i <;> cases j <;> simp [slice, rectSum, e, f, Matrix.sum_apply]

private def Realized (a b c m : ℕ) : Prop :=
  ∃ A : Table a b c, Feasible A ∧ mass A = (m : ℝ)

private theorem Realized.add (ha : Realized a b c m) (hb : Realized a p q n) :
    Realized a (b + p) (c + q) (m + n) := by
  obtain ⟨A, hA, ha⟩ := ha
  obtain ⟨B, hB, hb⟩ := hb
  refine ⟨fun i => rectSum (A i) (B i), ?_, ?_⟩
  · intro x y
    rw [rectSum_slice]
    exact rectSum_bound (hA x) (hB x) y
  · simp only [mass, rectSum_sq, Finset.sum_add_distrib, Nat.cast_add]
    exact congrArg₂ (· + ·) ha hb

private theorem empty_rows (a q : ℕ) : Realized a 0 q 0 := by
  refine ⟨0, ?_, ?_⟩
  · intro x y
    simp [slice, vecSq]
  · simp [mass, matSq]

private theorem Realized.pad (h : Realized a b c m) (hc : c ≤ q) :
    Realized a b q m := by
  simpa only [Nat.add_zero, Nat.add_sub_of_le hc] using h.add (empty_rows a (q - c))

private theorem Realized.copies (h : Realized a d d (a * d)) (k : ℕ) :
    Realized a (k * d) (k * d) (a * (k * d)) := by
  induction k with
  | zero => simpa using empty_rows a 0
  | succ k ih =>
    rw [Nat.succ_mul, Nat.mul_add]
    exact ih.add h

private theorem full_score (hd : d = 4 ∨ d = 8) (ha : a ≤ d) :
    score a d d = a * d := by
  have hx : ∀ i j : Fin d, (i.val ^^^ j.val) < d := by
    rcases hd with rfl | rfl <;> decide +kernel
  have hu (i : Fin a) (j : Fin d) : (i.val ^^^ j.val) < d := hx (Fin.castLE ha i) j
  simp [score, hu]

/-- Realize the complete multiplication blocks and the maximal final
rectangle allowed by the excess number of output coordinates. -/
theorem tile {d a b c : ℕ} (hd : d = 4 ∨ d = 8) (ha : a ≤ d) (hbc : b ≤ c) :
    ∃ A : Table a b c, Feasible A ∧ mass A = (tiled d a b c : ℝ) := by
  have hd8 : d ≤ 8 := by omega
  have ha8 := ha.trans hd8
  have hb8 : b % d ≤ 8 := (Nat.mod_lt b (by omega : 0 < d)).le.trans hd8
  have hfull : Realized a d d (a * d) := by
    rw [← full_score hd ha]
    exact octonion ha8 hd8 hd8
  let w := min d (b % d + (c - b))
  have hlast : Realized a (b % d) w (score a (b % d) w) :=
    octonion ha8 hb8 ((min_le_left _ _).trans hd8)
  have h := (hfull.copies (b / d)).add (hlast.pad (min_le_right d (b % d + (c - b))))
  have hb : b / d * d + b % d = b := by rw [Nat.mul_comm, Nat.div_add_mod]
  have hc : b / d * d + (b % d + (c - b)) = c := by omega
  rw [hb, hc] at h
  exact h

end TensorFrontiers.TR19.Small
