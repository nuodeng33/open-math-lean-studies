module

public import RankCompetition.NR01.OddCounts

/-! Five-dimensional counts in nine or ten coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten
open RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {U : Submodule ℝ (I → ℝ)} {c : I → ℝ}

private lemma local_count {j : ℕ} (h : j ≤ 5) :
    2 + 6 * contribution 5 1 j =
      2 * contribution 5 2 j + 12 * contribution 5 0 j := by
  interval_cases j <;> decide

theorem count_formula (hg : Generic U c) (hU : NoRay U) (hd : finrank ℝ U = 5)
    (hn : 0 < Fintype.card (Points U c)) :
    Fintype.card (Points U c) + 6 * num U c 1 = 2 * num U c 2 + 12 := by
  obtain ⟨j,hj,hh⟩ := hg.counts hU hd
  have he : ∑ x, (2 + 6 * contribution 5 1 (j x)) =
      ∑ x, (2 * contribution 5 2 (j x) + 12 * contribution 5 0 (j x)) :=
    sum_congr rfl fun x _ => local_count (hj x)
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum,
    sum_add_distrib, ← mul_sum, ← mul_sum, ← hh 1 (by decide), ← hh 2 (by decide),
    ← hh 0 (by decide)] at he
  have h₀ := num_le U c 0
  rw [Nat.choose_zero_right] at h₀
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hn
  have hp : 0 < num U c 0 :=
    card_pos.mpr ⟨∅,mem_faces.mpr ⟨rfl,x,empty_subset _⟩⟩
  omega

theorem counts {W : Submodule ℝ (Fin 10 → ℝ)} {b : Fin 10 → ℝ}
    (hg : Generic W b) (hW : NoRay W) (hd : finrank ℝ W = 5)
    (hn : 39 ≤ Fintype.card (Points W b)) :
    num W b 1 = 10 ∧
      ((Fintype.card (Points W b) = 40 ∧ num W b 2 = 44) ∨
        (Fintype.card (Points W b) = 42 ∧ num W b 2 = 45)) := by
  have he := count_formula hg hW hd (by omega)
  have h₁ := num_le W b 1
  have hi := incidence W b 1
  rw [Fintype.card_fin,Nat.choose_one_right] at h₁
  rw [Fintype.card_fin] at hi
  norm_num at hi
  omega

end RankCompetition.NR01.Odd.Ten
