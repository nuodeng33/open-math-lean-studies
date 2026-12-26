module

public import RankCompetition.NR01.TransferThreeFactors

/-! An explicit symmetric nonnegative trifactorization and the
operation of adjoining two labels paired by opposite directions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical Matrix

namespace RankCompetition.NR01.Transfer
variable {V : Type*} {r : ℕ} {D E : Matrix V V ℝ}

def SymmetricFactors (D : Matrix V V ℝ) (r : ℕ) :=
  ∃ (B : V → Fin r → ℝ) (M : Fin r → Fin r → ℝ),
    (∀ x i, 0 ≤ B x i) ∧ (∀ i j, M i j = M j i) ∧ (∀ i j, 0 ≤ M i j) ∧
    ∀ x y, D x y = ∑ i, ∑ j, B x i * M i j * B y j

lemma SymmetricFactors.matrices (h : SymmetricFactors D r) :
    ∃ (B : Matrix V (Fin r) ℝ) (M : Matrix (Fin r) (Fin r) ℝ),
      (∀ x i, 0 ≤ B x i) ∧ (∀ i j, M i j = M j i) ∧ (∀ i j, 0 ≤ M i j) ∧
      D = B * M * Bᵀ := by
  obtain ⟨B,M,hb,hs,hm,he⟩ := h
  refine ⟨Matrix.of B,Matrix.of M,hb,hs,hm,?_⟩
  ext x y
  rw [he,Matrix.mul_apply,sum_comm]
  exact sum_congr rfl fun j _ => by rw [Matrix.mul_apply,sum_mul];rfl

def paired (M : Fin r → Fin r → ℝ) : Fin (r+2) → Fin (r+2) → ℝ :=
  Fin.cons (Fin.cons 0 (Fin.cons 2 0))
    (Fin.cons (Fin.cons 2 (Fin.cons 0 0))
      (fun i => Fin.cons 0 (Fin.cons 0 (M i))))

lemma paired_nonneg {M : Fin r → Fin r → ℝ} (hm : ∀ i j, 0 ≤ M i j) :
    ∀ i j, 0 ≤ paired M i j := by
  intro i j
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => simp [paired]
    | succ j => cases j using Fin.cases <;> simp [paired]
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp [paired]
      | succ j => cases j using Fin.cases <;> simp [paired]
    | succ i =>
      cases j using Fin.cases with
      | zero => simp [paired]
      | succ j => cases j using Fin.cases <;> simp [paired,hm]

lemma paired_symm {M : Fin r → Fin r → ℝ} (hs : ∀ i j, M i j = M j i) :
    ∀ i j, paired M i j = paired M j i := by
  intro i j
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases <;> simp [paired]
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp [paired]
      | succ j => cases j using Fin.cases <;> simp [paired]
    | succ i =>
      cases j using Fin.cases with
      | zero => simp [paired]
      | succ j =>
        cases j using Fin.cases with
        | zero => simp [paired]
        | succ j => simpa [paired] using hs i j

theorem SymmetricFactors.add_pair (h : SymmetricFactors D r) (a b : V → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (he : ∀ x y, E x y = 2*a x*b y + (2*b x*a y + D x y)) :
    SymmetricFactors E (r+2) := by
  obtain ⟨B,M,hB,hS,hM,hD⟩ := h
  let F : V → Fin (r+2) → ℝ := fun x => Fin.cons (a x) (Fin.cons (b x) (B x))
  refine ⟨F,paired M,?_,paired_symm hS,paired_nonneg hM,?_⟩
  · intro x i
    cases i using Fin.cases with
    | zero => simpa [F] using ha x
    | succ i => cases i using Fin.cases <;> simp [F,hb,hB]
  intro x y
  rw [he,hD]
  simp [F,paired,Fin.sum_univ_succ]
  ring

end RankCompetition.NR01.Transfer
