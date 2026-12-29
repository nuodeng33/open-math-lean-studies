module

public import RankCompetition.NR01.GaleSweepAll

/-!
Exact nonnegative rank in the unmodified cosine formulation of NR-01.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Public

open Real

variable {n r : ℕ}

/-- Expose the unnormalized slack and both arbitrary real matrices.
No rank balance, nondegeneracy or symmetry assumption enters the statement. -/
theorem rank_at_least_ten (hn : 25 ≤ n)
    (W : Fin n → Fin r → ℝ) (H : Fin r → Fin n → ℝ)
    (hW : ∀ i a, 0 ≤ W i a) (hH : ∀ a j, 0 ≤ H a j)
    (h : ∀ i j : Fin n, cos (π/n) - cos ((2*(i.val:ℝ)+1-2*j.val)*π/n) =
      ∑ a, W i a * H a j) : 10 ≤ r := by
  exact Gale.Sweep.at_least_ten hn ⟨W,H,hW,hH,fun i j => (slack_eq _ i j).trans (h i j)⟩

/-- The minimum is taken over all finite inner dimensions, including zero. -/
theorem rank_twenty_five_to_thirty_two (hl : 25 ≤ n) (hu : n ≤ 32) :
    IsLeast {s : ℕ | ∃ (W : Fin n → Fin s → ℝ) (H : Fin s → Fin n → ℝ),
      (∀ i a, 0 ≤ W i a) ∧ (∀ a j, 0 ≤ H a j) ∧
      ∀ i j : Fin n, cos (π/n) - cos ((2*(i.val:ℝ)+1-2*j.val)*π/n) =
        ∑ a, W i a * H a j} 10 := by
  refine ⟨?_,?_⟩
  · obtain ⟨W,H,hW,hH,h⟩ := (Gale.Sweep.ten hl hu).1
    exact ⟨W,H,hW,hH,fun i j => (slack_eq _ i j).symm.trans (h i j)⟩
  rintro r ⟨W,H,hW,hH,h⟩
  exact rank_at_least_ten hl W H hW hH h

end RankCompetition.NR01.Public
