module

public import PolygonXC.Capacity

/-! The resulting competition gap survives bounded perturbations of the data. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace PolygonXC.Dictionary
open StructureCompetition Set

variable {n m j r : ℕ}

def adaptive (A : Fin n → Fin m → ℝ) (r : ℕ) :=
  W_inf (strategy (n := n) (r := r)) (range (columns A))

private theorem has_dict (n r : ℕ) : Nonempty (Dict n r) :=
  ⟨fun _ _ => ⟨0, by constructor <;> norm_num⟩⟩

theorem adaptive_le [NeZero m] (A : Fin n → Fin m → ℝ) (r : ℕ) (hj : 1 ≤ j) :
    adaptive A r ≤ menuValue A r j := by
  let _ := has_dict n r
  exact W_inf_le_W _ (finite_range _).isCompact (range_nonempty _) strategy_ne hj

theorem adaptive_zero [NeZero m] (A : Fin n → Fin m → ℝ)
    (ha : ∀ i l, 0 ≤ A i l ∧ A i l ≤ 1) (hr : 1 ≤ r) : adaptive A r = 0 :=
  le_antisymm ((adaptive_le A r (NeZero.pos m)).trans_eq (each_column A ha hr))
    (W_inf_nonneg _ (finite_range _).isCompact (range_nonempty _))

theorem robust [NeZero m] (A : Fin n → Fin m → ℝ)
    (ha : ∀ i l, 0 ≤ A i l ∧ A i l ≤ 1) (hr : 1 ≤ r) (hj : 1 ≤ j)
    (hg : 0 < menuValue A r j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : Fin n → Fin m → ℝ, (∀ i l, |A i l - B i l| ≤ δ) →
      adaptive B r + δ ≤ menuValue B r j ∧
      δ ≤ Gamma (strategy (n := n) (r := r)) (range (columns B)) := by
  let δ := menuValue A r j / 3
  have hp : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hp,?_⟩
  intro B hb
  have hd : dist (columns A) (columns B) ≤ δ := by
    rw [dist_pi_le_iff hp.le]
    intro l
    rw [dist_pi_le_iff hp.le]
    intro i
    rw [Real.dist_eq]
    exact hb i l
  have h₁ := (adaptive_le B r (NeZero.pos m)).trans (menu_close B A r (NeZero.pos m))
  rw [each_column A ha hr, zero_add,dist_comm] at h₁
  have h₂ : adaptive B r + δ ≤ menuValue B r j := by
    have h₃ : menuValue A r j = 3 * δ := by unfold δ; ring
    linarith only [menu_close A B r hj,h₁,h₃,hd]
  have h₄ : menuValue B r j ≤ menuValue B r 1 := by
    let _ := has_dict n r
    exact W_antitone _ (finite_range _).isCompact (range_nonempty _) le_rfl hj
  refine ⟨h₂,?_⟩
  change δ ≤ menuValue B r 1 - adaptive B r
  exact le_sub_iff_add_le.mpr ((add_comm _ _).trans_le (h₂.trans h₄))

/-- A single matrix for each side length witnesses all the budget obstructions.
The neighbourhood is allowed to depend on both budgets. -/
theorem obstruction (n : ℕ) (hn : 0 < n) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      (∀ i l, 0 ≤ A i l ∧ A i l ≤ 1) ∧ A.rank ≤ 3 ∧
      ∀ (r j : ℕ), 1 ≤ r → 1 ≤ j → j * (r+3)^2 < 4*n →
        adaptive A r = 0 ∧ 0 < menuValue A r j ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ B : Fin n → Fin n → ℝ, (∀ i l, |A i l - B i l| ≤ δ) →
          adaptive B r + δ ≤ menuValue B r j ∧
          δ ≤ Gamma (strategy (n := n) (r := r)) (range (columns B)) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨t,ht⟩ := independent_exists n
  refine ⟨tangent t, tangent_bounds t, tangent_rank t,?_⟩
  intro r j hr hj h
  have hm := menu_pos t ht hj h
  exact ⟨adaptive_zero _ (tangent_bounds t) hr, hm, robust _ (tangent_bounds t) hr hj hm⟩

end PolygonXC.Dictionary
