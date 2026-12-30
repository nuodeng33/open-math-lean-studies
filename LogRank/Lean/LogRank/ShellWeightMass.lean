module

public import LogRank.ShellWeightGram

/-! The squared entries of the positive square root define a pair distribution.
Its character coefficients are nonnegative and have total mass at most the rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Shell

open Finset Matrix Fork Halo Layers
open scoped Classical

variable {r : ℕ}

variable {B O E : Matrix (Fin r → ZMod 2) (Fin r → ZMod 2) ℝ}

def pairWeight (B : Matrix (Fin r → ZMod 2) (Fin r → ZMod 2) ℝ)
    (i j : Fin r → ZMod 2) : ℝ :=
  (B i j)^2 / Fintype.card (Fin r → ZMod 2)

theorem pairWeight_nonneg (B : Matrix (Fin r → ZMod 2) (Fin r → ZMod 2) ℝ)
    (i j : Fin r → ZMod 2) : 0 ≤ pairWeight B i j := by
  unfold pairWeight
  positivity

theorem pairWeight_sum (hb : B.PosSemidef) (hs : B*B = O)
    (hO : ∀ i, O i i = 1) : (∑ i, ∑ j, pairWeight B i j) = 1 := by
  simp only [pairWeight,← sum_div,← Angle.mass_sum]
  rw [Angle.mass,Angle.sym hb,hs,trace_one_diag hO]
  exact div_self (by positivity)

theorem pairWeight_fourier (hb : B.PosSemidef) (t : Fin r → ZMod 2) :
    0 ≤ ∑ i, ∑ j, pairWeight B i j * walshChar t (i+j) := by
  have hh := Angle.trace_mixed hb (twist_psd hb t)
  rw [← Angle.sym (twist_psd hb t)] at hh
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply,twist,of_apply] at hh
  simp only [pairWeight,div_mul_eq_mul_div,← sum_div]
  refine div_nonneg (le_trans hh (le_of_eq ?_)) (by positivity)
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

private theorem character_sum (i j : Fin r → ZMod 2) :
    (∑ t, walshChar t (i+j)) =
      if i = j then (Fintype.card (Fin r → ZMod 2) : ℝ) else 0 := by
  simp_rw [character_add,walshChar_symm _ i,walshChar_symm _ j]
  have h := (walsh r).gram i j
  by_cases he : i = j
  · rw [ite_eq_left he] at h ⊢
    exact h
  rw [ite_eq_right he] at h ⊢
  exact h

theorem pairWeight_mass (hb : B.PosSemidef) (hs : B*B = O)
    (hO : ∀ i, O i i = 1) :
    (∑ t, ∑ i, ∑ j, pairWeight B i j * walshChar t (i+j)) ≤ (O.rank : ℝ) := by
  refine le_trans (le_of_eq ?_) (diag_mass hb hs hO)
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp_rw [← Finset.mul_sum,character_sum]
  rw [sum_eq_single i]
  · rw [ite_eq_left rfl,pairWeight,div_mul_cancel₀ _ (by positivity)]
  · intro j _ hj
    rw [ite_eq_right (Ne.symm hj),mul_zero]
  simp

end LogRank.Shell
