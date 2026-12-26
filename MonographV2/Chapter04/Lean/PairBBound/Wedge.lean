module

public import Mathlib.Tactic

/-! PAIR-CHARTS. A norm-maximizing coordinate gives a uniformly bounded multiplier and controls every residual row. -/
@[expose] public section
namespace MultiplicationBudget.PairBBound
open Filter Topology Set Polynomial
noncomputable section

abbrev Column := Fin 3 → ℝ

def minor (x y : Column) (i j : Fin 3) := x i*y j-x j*y i
def wedge (x y : Column) := ‖minor x y‖

variable {x y : Column} {δ : ℝ}

lemma wedge_nonnegative (x y : Column) : 0 ≤ wedge x y := norm_nonneg _

lemma wedge_symmetric (x y : Column) : wedge x y = wedge y x := by
  have he : minor x y = -minor y x := by
    funext i j
    simp only [minor,Pi.neg_apply]
    ring
  rw [wedge,wedge,he,norm_neg]

lemma minor_bound (x y : Column) (i j : Fin 3) : |minor x y i j| ≤ wedge x y := by
  rw [←Real.norm_eq_abs]
  exact (norm_le_pi_norm _ j).trans (norm_le_pi_norm _ i)

lemma wedge_zero (x y : Column) :
    wedge x y = 0 ↔ ∀ i j, x i*y j = x j*y i := by
  rw [wedge,norm_eq_zero]
  constructor
  · intro h i j
    exact sub_eq_zero.mp (congrFun (congrFun h i) j)
  intro h
  funext i j
  exact sub_eq_zero.mpr (h i j)

lemma attained (x : Column) : ∃ i, |x i| = ‖x‖ := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|) Finset.univ_nonempty
  exact ⟨i,le_antisymm (by rw [←Real.norm_eq_abs];exact norm_le_pi_norm x i)
    ((pi_norm_le_iff_of_nonneg (abs_nonneg (x i))).mpr (fun j => by rw [Real.norm_eq_abs];exact hi j (by simp)))⟩

lemma bounded_multiplier (h : ‖y‖ ≤ ‖x‖) (hx : 0 < ‖x‖) :
    ∃ k : ℝ, |k| ≤ 1 ∧ ∀ j, ‖x‖ * |y j-k*x j| ≤ wedge x y := by
  obtain ⟨i,hi⟩ := attained x
  have hp : 0 < |x i| := hi.symm ▸ hx
  have hn := abs_pos.mp hp
  refine ⟨y i/x i,?_,?_⟩
  · rw [abs_div,div_le_iff₀ hp,one_mul,hi,←Real.norm_eq_abs]
    exact (norm_le_pi_norm y i).trans h
  intro j
  rw [←hi,←abs_mul,show x i*(y j-y i/x i*x j) = minor x y i j by
    unfold minor;field_simp]
  exact minor_bound x y i j

theorem dichotomy (hl : max ‖x‖ ‖y‖ > 0) :
    (∃ k : ℝ, |k| ≤ 1 ∧ ‖y‖ ≤ ‖x‖ ∧ ∀ j, ‖x‖ * |y j-k*x j| ≤ wedge x y) ∨
    (∃ k : ℝ, |k| ≤ 1 ∧ ‖x‖ ≤ ‖y‖ ∧ ∀ j, ‖y‖ * |x j-k*y j| ≤ wedge x y) := by
  rcases le_total ‖y‖ ‖x‖ with h|h
  · obtain ⟨k,hk,he⟩ := bounded_multiplier h (by rwa [max_eq_left h] at hl)
    exact Or.inl ⟨k,hk,h,he⟩
  obtain ⟨k,hk,he⟩ := bounded_multiplier h (by rwa [max_eq_right h] at hl)
  rw [wedge_symmetric] at he
  exact Or.inr ⟨k,hk,h,he⟩

end
end MultiplicationBudget.PairBBound
