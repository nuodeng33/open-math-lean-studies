module

public import FixedXC.SupportField

/-!
At fixed dimension, one matrix forces a class-size bound for every individual
dictionary in an exact menu. Smaller budgets give positive, stable error.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace FixedXC

open PolygonXC PolygonXC.Dictionary StructureCompetition
open scoped Matrix
variable {d n : ℕ}

/-- The same bounded matrix works simultaneously for all menu sizes and widths. -/
theorem generic_menu_lower (hd : 2 ≤ d) (hn : d+1 ≤ n) :
    ∃ A : Matrix (Fin (n * (d+1))) (Fin n) ℝ,
      (∀ i l, 0 ≤ A i l ∧ A i l ≤ 1) ∧ A.rank ≤ d+1 ∧
      ∀ r j : ℕ, 1 ≤ j → menuValue A r j = 0 → 4 * (d * n) ≤ j * (r + d + 1) ^ 2 := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨q⟩ := SupportFrame.exists_of_size hd hn
  exact ⟨q.matrix, q.bounds, q.rank_le, fun _ _ ↦ q.menu_lower⟩

/-- The class obstruction persists with a strictly positive tolerance.
The neighbourhood may depend on both budgets. -/
theorem generic_menu_obstruction (hd : 2 ≤ d) (hn : d+1 ≤ n) :
    ∃ A : Matrix (Fin (n * (d+1))) (Fin n) ℝ,
      (∀ i l, 0 ≤ A i l ∧ A i l ≤ 1) ∧ A.rank ≤ d+1 ∧
      ∀ r j : ℕ, 1 ≤ r → 1 ≤ j → j * (r + d + 1) ^ 2 < 4 * (d * n) →
        adaptive A r = 0 ∧ 0 < menuValue A r j ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ B : Fin (n * (d+1)) → Fin n → ℝ, (∀ i l, |A i l - B i l| ≤ δ) →
          adaptive B r + δ ≤ menuValue B r j ∧
          δ ≤ Gamma (strategy (n := n * (d+1)) (r := r)) (Set.range (columns B)) := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨A, hb, hrank, hl⟩ := generic_menu_lower hd hn
  refine ⟨A, hb, hrank, fun r j hr hj hsmall ↦ ?_⟩
  have hz := adaptive_zero A hb hr
  have hnn := hz.symm.trans_le (adaptive_le A r hj)
  have hpos : 0 < menuValue A r j :=
    lt_of_le_of_ne hnn (fun h ↦ hsmall.not_ge (hl r j hj h.symm))
  exact ⟨hz, hpos, robust A hb hr hj hpos⟩

/-- Translating the one-dictionary obstruction back to ordinary nonnegative rank. -/
theorem SupportFrame.rank_lower [NeZero n] (q : SupportFrame d n) :
    4 * (d * n) ≤ (nonnegativeRank q.matrixᵀ + d + 1) ^ 2 := by
  let r := nonnegativeRank q.matrixᵀ
  obtain ⟨U, hu, hw⟩ :=
    nonnegativeRank_attained (A := q.matrixᵀ) (fun i j ↦ (q.bounds j i).1)
  choose V hv he using hw
  have hq : Width q.matrix r := by
    refine ⟨V, hv, fun j ↦ ⟨U j, hu j, fun i ↦ ?_⟩⟩
    exact (he i j).trans (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  obtain ⟨D, a, ha⟩ := normalized (fun i j ↦ (q.bounds i j).2.trans (by norm_num)) hq
  have hc := q.class_bound D Finset.univ (fun i _ ↦ ⟨a i, ha i⟩)
  simpa [r] using hc

theorem worstRank_lower (hd : 2 ≤ d) (hn : d+1 ≤ n) :
    4 * (d * n) ≤ (worstRank (d+1) n + d + 1) ^ 2 := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨q⟩ := SupportFrame.exists_of_size hd hn
  have h := nonnegativeRank_le_worstRank (A := q.matrixᵀ)
    (fun i j ↦ (q.bounds j i).1) ((Matrix.rank_transpose _).le.trans q.rank_le)
  exact q.rank_lower.trans (Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.add_le_add_right h d) 1) 2)

end FixedXC
