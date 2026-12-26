module

public import TensorFrontiers.TR19.Odd.Pencil

/-!
# Odd square slices in an arbitrary number of directions

Rotate the first two slices so the first one is singular. The remaining
directions stay orthonormal, so a uniform operator bound passes to them.
Iterating saves all but one of the potential rank losses.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TensorFrontiers.TR19.Square

open Pencil

variable {k p : ℕ}

/-- A family of square matrix slices. -/
abbrev Family (k p : ℕ) := Fin k → Matrix (Fin p) (Fin p) ℝ

/-- First-mode contraction. -/
def combine (A : Family k p) (x : Fin k → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  ∑ i, x i • A i

/-- Squared operator bound on every unit combination of slices. -/
def Controls (A : Family k p) (c : ℝ) : Prop :=
  ∀ x, vecSq x = 1 → Bound (combine A x) c

/-- Total squared Frobenius norm of the slices. -/
def weight (A : Family k p) : ℝ := ∑ i, matSq (A i)

private theorem two_slice {A : Family (k + 2) p} {c : ℝ} (h : Controls A c)
    {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    Bound (a • A 0 + b • A (Fin.succ 0)) c := by
  let x : Fin (k + 2) → ℝ := Matrix.vecCons a (Matrix.vecCons b 0)
  have hx : vecSq x = 1 := by simp [x, vecSq, Fin.sum_univ_succ, hab]
  simpa [combine, x, Fin.sum_univ_succ] using h x hx

private def remainder (A : Family (k + 2) p) (a b : ℝ) : Family (k + 1) p :=
  Matrix.vecCons ((-b) • A 0 + a • A (Fin.succ 0)) (fun i => A i.succ.succ)

private theorem controls_remainder {A : Family (k + 2) p} {c : ℝ} (h : Controls A c)
    {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) : Controls (remainder A a b) c := by
  intro x hx
  let y := Matrix.vecCons (x 0 * (-b)) (Matrix.vecCons (x 0 * a) (fun i : Fin k => x i.succ))
  have hy : vecSq y = 1 := by
    unfold vecSq at hx ⊢
    rw [Fin.sum_univ_succ] at hx
    simp only [y, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
    rw [← add_assoc, mul_pow, mul_pow, neg_sq, ← mul_add, add_comm (b ^ 2), hab, mul_one]
    exact hx
  have heq : combine (remainder A a b) x = combine A y := by
    simp [combine, remainder, y, Fin.sum_univ_succ, smul_add, smul_smul, add_assoc]
  rw [heq]
  exact h y hy

private theorem rotate_weight (A : Family (k + 2) p) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    weight A = matSq (a • A 0 + b • A (Fin.succ 0)) + weight (remainder A a b) := by
  simp only [weight, remainder, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  rw [← add_assoc, ← add_assoc, rotate _ _ hab]

/-- For odd square slices, all but the last direction can be made singular. -/
theorem weight_le_odd {c : ℝ} (hp : Odd p) (hc : 0 ≤ c)
    (A : Family k p) (h : Controls A c) :
    weight A ≤ (k * (p - 1 : ℝ) + 1) * c := by
  induction k with
  | zero => simpa [weight] using hc
  | succ k ih =>
    cases k with
    | zero =>
      have h1 : Bound (A 0) c := by
        have hh := h (fun _ => 1) (by simp [vecSq])
        simpa [combine] using hh
      simpa [weight] using matSq_le h1
    | succ k =>
      obtain ⟨a,b,hab,hdet⟩ := singular_combination hp (A 0) (A (Fin.succ 0))
      rw [rotate_weight A hab]
      have h0 := matSq_le_of_singular (two_slice h hab) hdet
      have htail := ih _ (controls_remainder h hab)
      apply (add_le_add h0 htail).trans
      push_cast
      exact le_of_eq (by ring)

/-- Equality leaves a unit direction with a full slice. The induction follows
the *same* rotations as the bound, so the witness is in the original axes. -/
theorem exists_full_slice (hk : 0 < k) (hp : Odd p)
    (A : Family k p) (h : Controls A 1) (he : weight A = k * (p - 1 : ℝ) + 1) :
    ∃ x, vecSq x = 1 ∧ matSq (combine A x) = p := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨fun _ => 1, by simp [vecSq], ?_⟩
      simpa [weight, combine] using he
    | succ k =>
      obtain ⟨a,b,hab,hdet⟩ := singular_combination hp (A 0) (A (Fin.succ 0))
      rw [rotate_weight A hab] at he
      have h0 := matSq_le_of_singular (two_slice h hab) hdet
      have hr := controls_remainder h hab
      have htail := weight_le_odd hp zero_le_one _ hr
      have eq : weight (remainder A a b) = (↑(k+1 : ℕ)) * (p - 1 : ℝ) + 1 := by
        push_cast at *
        linarith only [he, h0, htail]
      obtain ⟨x,hx,hA⟩ := ih (by omega) _ hr eq
      let y := Matrix.vecCons (x 0 * (-b)) (Matrix.vecCons (x 0 * a) (fun i : Fin k => x i.succ))
      have hy : vecSq y = 1 := by
        unfold vecSq at hx ⊢
        rw [Fin.sum_univ_succ] at hx
        simp only [y, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
        rw [← add_assoc, mul_pow, mul_pow, neg_sq, ← mul_add, add_comm (b ^ 2), hab, mul_one]
        exact hx
      have heq : combine (remainder A a b) x = combine A y := by
        simp [combine, remainder, y, Fin.sum_univ_succ, smul_add, smul_smul, add_assoc]
      exact ⟨y, hy, by rwa [← heq]⟩

end TensorFrontiers.TR19.Square
