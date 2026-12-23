module

public import DiffuseObstruction.Raw

@[expose] public section
namespace MultiplicationBudget.DiffuseObstruction
open Packing Packing.Scale Pools CutRanks Variations AlgebraicBoundary Finset SharpLimits Specialization
noncomputable section

open SecondTerm Filter Asymptotics

variable {γ C₀ C η : ℝ} {n r : ℕ → ℕ}

/-- PROB-PACK, opening proposition. Every such sequence of
field points has bounded gate counts, without assuming any
common field, cut or distribution for its different terms. -/
theorem sequence_bound (hg : 0 < γ) (hp : 0 ≤ C) (he : 0 < η)
    (points : ∀ i, Witness (n i) (r i) γ C₀ C η)
    (cost : (fun i => ((totalCost (n i)-r i:ℕ):ℝ)) =O[atTop]
      (fun i => (n i:ℝ)^2/T (n i))) :
    ∃ N : ℕ, ∀ i, n i ≤ N := by
  obtain ⟨D,hh⟩ := isBigO_iff.mp cost
  obtain ⟨j,bound⟩ := eventually_atTop.mp hh
  obtain ⟨k,big⟩ := eventually_atTop.mp (T_atTop.eventually_gt_atTop 0)
  obtain ⟨u,limit⟩ := DiffuseObstruction.bounded D C₀ hg hp he
  refine ⟨max (max u k) ((range j).sup n),?_⟩
  intro i
  rcases lt_or_ge i j with small|large
  · exact (le_sup (f := n) (mem_range.mpr small)).trans (le_max_right ..)
  apply le_trans _ (le_max_left ..)
  rcases lt_or_ge (n i) k with low|high
  · exact low.le.trans (le_max_right ..)
  apply le_trans _ (le_max_left ..)
  apply limit _ _ (points i)
  have h := bound i large
  have pos := big (n i) high
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity),←mul_div_assoc,le_div_iff₀ pos] at h
  exact h

theorem impossible (hg : 0 < γ) (hp : 0 ≤ C) (he : 0 < η)
    (points : ∀ i, Witness (n i) (r i) γ C₀ C η)
    (cost : (fun i => ((totalCost (n i)-r i:ℕ):ℝ)) =O[atTop]
      (fun i => (n i:ℝ)^2/T (n i))) (goes : Tendsto n atTop atTop) : False := by
  obtain ⟨N,upper⟩ := sequence_bound hg hp he points cost
  obtain ⟨i,h⟩ := (goes.eventually_gt_atTop N).exists
  exact h.not_ge (upper i)

end
end MultiplicationBudget.DiffuseObstruction
