import SkewTopWeight
import Mathlib.Data.Fintype.CardEmbedding

namespace SkewTop

open Equiv Equiv.Perm
variable {n : ℕ}
open Module
variable {V : Type*} [AddCommGroup V] [Module ℚ V] {B : Form V}

theorem recipe_size (n : ℕ) :
    Fintype.card (Recipe n) = n.factorial * 2^n := by
  unfold Recipe
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

theorem measure {w : Fin n → Bool → V} (hw : Standard B w) :
    total B (slot w) = (n.factorial:ℚ) * 2^n := by
  rw [total_recipes hw]
  simp_rw [paired hw]
  rw [Finset.sum_const, Finset.card_univ, recipe_size]
  simp

theorem term_exists [FiniteDimensional ℚ V] (h : Skew B) (hn : 2*n ≤ finrank ℚ V) :
    ∃ z : Sites n → V, total B z = (n.factorial:ℚ)*2^n ∧ total B z ≠ 0 := by
  obtain ⟨w,hw⟩ := frame h hn
  refine ⟨slot w, measure hw, ?_⟩
  rw [measure hw]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (pow_ne_zero _ (by decide))

end SkewTop
