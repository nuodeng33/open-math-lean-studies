import EdgeCodeWindow
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace EdgeCode

open Nat

def coreWidth := choose 22 11 - choose 22 10

theorem core : coreWidth = 58786 := by
  unfold coreWidth
  rw [choose_eq_factorial_div_factorial (by decide : 11 ≤ 22),
    choose_eq_factorial_div_factorial (by decide : 10 ≤ 22)]
  norm_num [factorial]

theorem two_lists (r : ℕ) :
    coreWidth * Fintype.card (Equiv.Perm (Fin r)) = 58786 * factorial r := by
  rw [core, Fintype.card_perm, Fintype.card_fin]

theorem one_list (r : ℕ) :
    coreWidth * Fintype.card (Fin r ↪ Fin (21+r)) =
      58786 * (21+r).descFactorial r := by
  rw [core, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

theorem one_list_ratio (r : ℕ) :
    coreWidth * Fintype.card (Fin r ↪ Fin (21+r)) * factorial 21 =
      58786 * factorial (21+r) := by
  rw [one_list, Nat.mul_assoc, Nat.mul_comm ((21+r).descFactorial r)]
  have hf := factorial_mul_descFactorial (show r ≤ 21+r by omega)
  rw [Nat.add_sub_cancel] at hf
  rw [hf]

theorem three_marks :
    coreWidth * Fintype.card (Equiv.Perm (Fin 3)) = 352716 ∧
    coreWidth * Fintype.card (Fin 3 ↪ Fin (21+3)) = 713897184 := by
  rw [two_lists, one_list]
  decide

end EdgeCode
