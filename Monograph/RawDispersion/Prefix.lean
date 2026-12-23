module

public import RawDispersion.Law

@[expose] public section
namespace MultiplicationBudget.RawDispersion
open CutRanks Variations Packing Packing.Scale DiffuseObstruction Polynomial SecondTerm Filter Finset
noncomputable section

variable {n r h t : ℕ} {γ : ℝ}

theorem prefix_bounds (e : Efficient n r h t) (pos : 0 ≤ γ) (small : γ ≤ 1/(h:ℝ)) :
    start n h ≤ ⌊(1-γ)*n⌋₊ ∧ ⌊(1-γ)*n⌋₊ ≤ n := by
  have hp : 0 < (h:ℝ) := Nat.cast_pos.mpr e.ph
  have bound : n ≤ 2*h*first n h := Scale.multiplicity h
    (le_trans (Nat.mul_le_mul_left _ (steps_large e.ph e.cycle)) e.large) e.ph
  have cmp : (n:ℝ) ≤ 2*h*first n h := by exact_mod_cast bound
  have cut : γ*n ≤ 2*(first n h:ℝ) := by
    apply (mul_le_mul_of_nonneg_right small (Nat.cast_nonneg n)).trans
    rw [one_div_mul_eq_div,div_le_iff₀ hp]
    linarith only [cmp]
  rw [start]
  refine ⟨Nat.le_floor ?_,Nat.floor_le_of_le ?_⟩
  · rw [Nat.cast_sub (by have := e.first_le; omega)]
    push_cast
    linarith only [cut]
  linarith only [mul_nonneg pos (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem near {c : ℝ} (time : 0 < T n)
    (paid : (((totalCost n-r:ℕ):ℝ)+n)*T n ≤ c*(n:ℝ)^2) :
    (n:ℝ)^2-c*(n:ℝ)^2/T n ≤ r := by
  rw [sub_le_comm]
  refine le_trans ?_ ((le_div_iff₀ time).mpr paid)
  have bound : (totalCost n:ℝ) ≤ ((totalCost n-r:ℕ):ℝ)+r := by
    exact_mod_cast (show totalCost n ≤ totalCost n-r+r by omega)
  rw [cost_real] at bound
  linarith only [bound,Nat.cast_nonneg n (α := ℝ)]

end
end MultiplicationBudget.RawDispersion
