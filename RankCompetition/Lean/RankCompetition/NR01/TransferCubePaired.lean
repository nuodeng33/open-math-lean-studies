module

public import RankCompetition.NR01.TransferCubeCongruence

/-! The usual reflection construction can retain a nonsingular
middle matrix throughout. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module Real
open scoped Classical Matrix

namespace RankCompetition.NR01.Transfer

variable {n r : ℕ}

def KernelFree (M : Fin r → Fin r → ℝ) :=
  ∀ x : Fin r → ℝ, (∀ i, ∑ j, M i j * x j = 0) → x = 0

def StrongFactors (D : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) :=
  ∃ (B : Fin n → Fin r → ℝ) (M : Fin r → Fin r → ℝ),
    (∀ x i, 0 ≤ B x i) ∧ (∀ i j, 0 ≤ M i j) ∧ KernelFree M ∧
      ∀ x y, D x y = ∑ i, ∑ j, B x i * M i j * B y j

lemma KernelFree.full {M : Fin r → Fin r → ℝ} (h : KernelFree M) :
    (Matrix.of M).rank = r := by
  have hi : Function.Injective (Matrix.of M).mulVecLin := by
    intro x y he
    exact sub_eq_zero.mp (h _ fun i => congrFun
      (show (Matrix.of M).mulVecLin (x-y) = 0 by rw [map_sub,he,sub_self]) i)
  rw [← Matrix.finrank_range_mulVecLin,LinearMap.finrank_range_of_inj hi,
    finrank_pi,Fintype.card_fin]

lemma StrongFactors.signed {D : Matrix (Fin n) (Fin n) ℝ} (h : StrongFactors D r) :
    SignedFactors D r := by
  obtain ⟨B,M,hb,hm,hk,he⟩ := h
  refine ⟨Matrix.of B,Matrix.of M,hb,?_,?_,?_⟩
  · intro i k
    rw [Matrix.mul_apply]
    exact sum_nonneg (fun j _ => mul_nonneg (hb i j) (hm j k))
  · have hl := Matrix.rank_mul_ge (Matrix.of B) (Matrix.of M)
    rw [hk.full,Fintype.card_fin] at hl
    exact le_antisymm (Matrix.rank_mul_le_left _ _) (by omega)
  ext i j
  rw [he,Matrix.mul_apply,sum_comm]
  exact sum_congr rfl fun k _ => by rw [Matrix.mul_apply,sum_mul];rfl

lemma KernelFree.next {M : Fin r → Fin r → ℝ} (h : KernelFree M) : KernelFree (paired M) := by
  intro x hx
  let y := fun i : Fin r => x i.succ.succ
  have hy : y = 0 := by
    apply h
    intro i
    simpa [y,paired,Fin.sum_univ_succ] using hx i.succ.succ
  ext i
  cases i using Fin.cases with
  | zero => simpa [paired,Fin.sum_univ_succ] using hx (Fin.succ (0 : Fin (r+1)))
  | succ i =>
    cases i using Fin.cases with
    | zero => simpa [paired,Fin.sum_univ_succ] using hx 0
    | succ i => exact congrFun hy i

lemma StrongFactors.next {D E : Matrix (Fin n) (Fin n) ℝ} (h : StrongFactors D r)
    (a b : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (he : ∀ i j, E i j = 2*a i*b j + (2*b i*a j + D i j)) :
    StrongFactors E (r+2) := by
  obtain ⟨B,M,hB,hM,hK,hD⟩ := h
  let F : Fin n → Fin (r+2) → ℝ := fun i => Fin.cons (a i) (Fin.cons (b i) (B i))
  refine ⟨F,paired M,?_,paired_nonneg hM,hK.next,?_⟩
  · intro i k
    cases k using Fin.cases with
    | zero => simpa [F] using ha i
    | succ k => cases k using Fin.cases <;> simp [F,hb,hB]
  intro i j
  rw [he,hD]
  simp [F,paired,Fin.sum_univ_succ]
  ring

end RankCompetition.NR01.Transfer
