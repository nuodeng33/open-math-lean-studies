module

public import TensorFrontiers.TR19.Quaternion.Bounds
public import Mathlib.Data.Matrix.Block

/-!
# Joining square blocks and restricting the number of slices

A block may give a different squared norm to the real direction (slice zero).
The two parameters in `Profile` track the common contribution and the extra
contribution in that one direction.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TensorFrontiers.TR19.Square

open Pencil
open scoped Matrix

variable {k l p q : ℕ}

private def join (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin q) (Fin q) ℝ) :
    Matrix (Fin (p + q)) (Fin (p + q)) ℝ :=
  (Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

private theorem matSq_join (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin q) (Fin q) ℝ) :
    matSq (join A B) = matSq A + matSq B := by
  unfold matSq vecSq
  let e : Fin p ⊕ Fin q ≃ Fin (p + q) := finSumFinEquiv
  rw [← e.sum_comp, Fintype.sum_sum_type]
  simp_rw [← e.sum_comp, Fintype.sum_sum_type]
  simp [join, e]

private theorem vecSq_split (x : Fin (p + q) → ℝ) :
    vecSq x =
      vecSq (fun i : Fin p => x (Fin.castAdd q i)) + vecSq (fun j : Fin q => x (Fin.natAdd p j)) := by
  unfold vecSq
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  rfl

private theorem bound_join {A : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin q) (Fin q) ℝ}
    (ha : Bound A 1) (hb : Bound B 1) : Bound (join A B) 1 := by
  intro x
  rw [join, Matrix.submatrix_vecMul_equiv, Matrix.vecMul_fromBlocks, vecSq_split,
    vecSq_split x, mul_add]
  simp only [Equiv.symm_symm, Function.comp_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr, Matrix.vecMul_zero,
    add_zero, zero_add]
  exact add_le_add (ha _) (hb _)

private theorem combine_join (A : Family k p) (B : Family k q) (x : Fin k → ℝ) :
    combine (fun i => join (A i) (B i)) x = join (combine A x) (combine B x) := by
  ext i j
  let e : Fin p ⊕ Fin q ≃ Fin (p + q) := finSumFinEquiv
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  cases i <;> cases j <;> simp [combine, join, e, Matrix.sum_apply]

/-- Slices have squared Frobenius norm `r`, with an extra `s` on slice zero. -/
def Profile (k p : ℕ) (r s : ℝ) : Prop :=
  ∃ A : Family k p, Controls A 1 ∧ ∀ i, matSq (A i) = r + if i.val = 0 then s else 0

variable {r s u v : ℝ}

theorem Profile.add (h : Profile k p r s) (h' : Profile k q u v) :
    Profile k (p + q) (r + u) (s + v) := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨B,hB,hb⟩ := h'
  refine ⟨fun i => join (A i) (B i), ?_, ?_⟩
  · intro x hx
    rw [combine_join]
    exact bound_join (hA x hx) (hB x hx)
  · intro i
    rw [matSq_join, ha, hb]
    split <;> ring

theorem Profile.init (h : Profile (k + 1) p r s) : Profile k p r s := by
  obtain ⟨A,hA,ha⟩ := h
  refine ⟨fun i => A i.castSucc, ?_, fun i => ha i.castSucc⟩
  intro x hx
  let y : Fin (k + 1) → ℝ := Fin.snoc x 0
  have hy : vecSq y = 1 := by
    unfold vecSq at hx ⊢
    rw [Fin.sum_univ_castSucc]
    simpa [y] using hx
  have heq : combine (fun i : Fin k => A i.castSucc) x = combine A y := by
    unfold combine
    rw [Fin.sum_univ_castSucc (fun i => y i • A i)]
    simp [y]
  rw [heq]
  exact hA y hy

theorem Profile.restrict (h : Profile k p r s) (hl : l ≤ k) : Profile l p r s := by
  induction hl with
  | refl => exact h
  | step _ ih => exact ih h.init

theorem Profile.realize (h : Profile k p r s) (hk : 0 < k) :
    ∃ A : Family k p, Controls A 1 ∧ weight A = k * r + s := by
  obtain ⟨A,hA,ha⟩ := h
  refine ⟨A,hA,?_⟩
  cases k with
  | zero => omega
  | succ k =>
    unfold weight
    rw [Fin.sum_univ_succ]
    simp [ha]
    ring

/-- Repeat a full norm-preserving block, after a single defective initial block. -/
theorem Profile.extend (h : Profile k p ((p : ℝ) - 1) 1)
    (hfull : Profile k q q 0) (b : ℕ) :
    Profile k (p + b * q) (↑(p + b * q) - (1 : ℝ)) 1 := by
  induction b with
  | zero => simpa using h
  | succ b ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    have hh := ih.add hfull
    push_cast at hh ⊢
    rw [show (p : ℝ) + b * q + q - 1 = (p + b * q - 1) + q by ring]
    simpa only [add_zero] using hh

end TensorFrontiers.TR19.Square
