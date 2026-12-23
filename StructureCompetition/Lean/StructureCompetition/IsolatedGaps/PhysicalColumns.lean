module

public import StructureCompetition.IsolatedGaps.SeedFold

/-! Connecting certificate columns with the actual free rows and the five allowed perturbations of D. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

def basisU (P : Prefix) (i : ℕ) : ℝ[X] :=
  if i = 0 then 1 else if i = 1 then X else if i = 2 then X^2
  else if i = 3 then X^4 else P.H

def dColumn (P : Prefix) (i : Fin 12) : ℝ[X] :=
  if i.val < 6 then 0 else if i.val < 11 then basisU P (i.val-6) else 0

def wColumn (l : Level) (P : Prefix) (i : Fin 12) : ℝ[X] :=
  if i.val < 5 then basisU P i.val
  else if i.val = 5 then P.H*P.T
  else if i.val < 11 then 0
  else if l = .six then X^11 else square P

lemma basisU_mem (P : Prefix) (i : ℕ) : basisU P i ∈ P.U := by
  unfold basisU
  split_ifs
  · exact early_le_U P early_one
  · exact early_le_U P early_X
  · exact early_le_U P early_X2
  · exact early_le_U P early_X4
  exact H_mem P

lemma column_d_mem (P : Prefix) (i : Fin 12) : dColumn P i ∈ P.U := by
  unfold dColumn
  split_ifs <;> first | exact P.U.zero_mem | exact basisU_mem P _

lemma w_basis (P : Prefix) (l : Level) (i : ℕ) : basisU P i ∈ old P l :=
  old_V _ _ (U_le_V _ (basisU_mem P i))

lemma w_twenty (P : Prefix) (l : Level) : P.H*P.T ∈ old P l := by
  rw [mul_comm]
  have h : P.T*P.H ∈ old P .six := new_mem _ _
  cases l
  · exact h
  · exact old_mem h
  exact old_mem (old_mem h)

lemma column_w_mem {l : Level} (P : Prefix) (i : Fin 12) (h : l ≠ .six ∨ i.val ≠ 11) :
    wColumn l P i ∈ old P l := by
  unfold wColumn
  split
  · exact w_basis P _ _
  split
  · exact w_twenty P _
  split
  · exact (old P l).zero_mem
  next hi =>
    have hh := h.resolve_right (by omega)
    rw [ite_eq_right hh]
    cases l
    · contradiction
    · exact new_mem _ _
    exact old_mem (new_mem _ _)

lemma real_U (l : Level) (σ : Side) (i : ℕ) :
    realizeTerms (listU l σ i) = basisU (witnessPrefix l σ) i := by
  unfold listU basisU
  split_ifs <;> first | exact real_H l σ | simp [realizeTerms]

theorem real_column (l : Level) (σ : Side) (i : Fin 12) :
    certifiedColumn l σ i =
      wColumn l (witnessPrefix l σ) i + seedQ l σ*dColumn (witnessPrefix l σ) i := by
  unfold certifiedColumn listColumn wColumn dColumn
  split_ifs <;> first | omega |
    simp only [product_real,real_H,real_U,real_Q,real_T,mul_zero,add_zero,zero_add,square,
      realizeTerms,Int.cast_one,C_1,one_mul]

end

end StructureCompetition.IsolatedGaps
