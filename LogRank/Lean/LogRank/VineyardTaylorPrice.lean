module

public import LogRank.VineyardTaylorEnergy

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Matrix Real Compression Square
open scoped Classical

variable {I J : Type} [Fintype I] {m n D : ℕ} {a : I → ℝ}

namespace Taylor

theorem sum_en (s : Finset J) (W : J → I → ℝ) :
    en (∑ j ∈ s, W j) ≤ (s.card:ℝ) * ∑ j ∈ s, en (W j) := by
  simp only [en_sum,Finset.sum_apply]
  rw [sum_comm (s := s),mul_sum]
  refine sum_le_sum fun i _ => ?_
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun j => W j i)

theorem shift_en (ha : en a ≤ 1) (D : ℕ) (F : Series I) (n : ℕ) :
    en (shift D a F n) ≤ ((D:ℝ)+1) * ((D.choose n:ℝ)^2 * ∑ m ∈ range (D+1), en (F m)) := by
  unfold shift
  apply le_trans (sum_en _ _)
  rw [card_range,Nat.cast_add,Nat.cast_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun m hm => (block_en ha _ _).trans ?_
  apply mul_le_mul_of_nonneg_right _ (en_nn _)
  exact pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (Nat.choose_le_choose n (Nat.lt_succ_iff.mp (mem_range.mp hm)))) _

theorem en_coeff (F : Series I) : en (coeff₁ F) = en (F 1) := by
  rw [en_sum,en_sum,Match.sum_cons]
  exact sum_congr rfl fun i _ => by
    rw [Fintype.sum_unique]
    have h : Match.cons i (default : Tape I 0) = (fun _ : Fin 1 => i) := by
      funext j
      rw [show j = 0 by omega,Match.cons_zero]
    rw [h]
    rfl

theorem shift_first (ha : en a ≤ 1) (D : ℕ) (F : Series I) :
    en (coeff₁ (shift D a F)) ≤ ((D:ℝ)+1)^3 * ∑ n ∈ range (D+1), en (F n) := by
  rw [en_coeff]
  apply (shift_en ha D F 1).trans
  have hD : D.choose 1 = D := by simp
  rw [hD,pow_succ' _ 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by linarith : (D:ℝ) ≤ (D:ℝ)+1) _)
    (sum_nonneg fun _ _ => en_nn _)) (by positivity)

end Taylor

end LogRank.Vineyard
