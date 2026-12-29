module

public import RankCompetition.NR01.GaleSevenEnd
public import RankCompetition.NR01.GaleEightEnd
public import RankCompetition.NR01.GaleSweepBook
public import RankCompetition.NR01.RegularTwentyFive

/-!
The cosine problem and its two-bank consequence for all orders through 32.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Public

open Real

variable {n r : ℕ}

theorem exact_iff_cosine :
    Exact n r ↔
    IsLeast {s : ℕ | ∃ (W : Fin n → Fin s → ℝ) (H : Fin s → Fin n → ℝ),
      (∀ i a, 0 ≤ W i a) ∧ (∀ a j, 0 ≤ H a j) ∧
      ∀ i j : Fin n, cos (π/n) - cos ((2*(i.val:ℝ)+1-2*j.val)*π/n) =
        ∑ a, W i a * H a j} r := by
  simp only [Exact, Factors, slack_eq]

theorem through_thirty_two (hl : 3 ≤ n) (hu : n ≤ 32) :
    Exact n (prediction n) := by
  by_cases h : n ≤ 16
  · exact Gale.Small.through_sixteen hl h
  by_cases hk : n ≤ 24
  · have ha : 17 ≤ n := by omega
    rw [Gale.Small.nine_prediction ha hk]
    exact Gale.Small.nine_exact ha hk
  exact Gale.Sweep.predicted (by omega) hu

theorem rank_initial (hl : 3 ≤ n) (hu : n ≤ 32) :
    IsLeast {s : ℕ | ∃ (W : Fin n → Fin s → ℝ) (H : Fin s → Fin n → ℝ),
      (∀ i a, 0 ≤ W i a) ∧ (∀ a j, 0 ≤ H a j) ∧
      ∀ i j : Fin n, cos (π/n) - cos ((2*(i.val:ℝ)+1-2*j.val)*π/n) =
        ∑ a, W i a * H a j}
      (let k := Nat.clog 2 n
       if n ≤ 2^(k-1) + 2^(k-2) then 2*k-1 else 2*k) :=
  exact_iff_cosine.mp (through_thirty_two hl hu)

/-- Each order has a positive stability radius common to all menu sizes.
The tests use repeated columns of the original matrix. -/
theorem competition_initial (hl : 3 ≤ n) (hu : n ≤ 32) :
    Shared.Uniform n (prediction n-1) ∧
    ∀ j : ℕ, 1 ≤ j → Shared.Separated n j (prediction n-1) := by
  have hs : ∀ j : ℕ, 1 ≤ j → Shared.Separated n j (prediction n-1) :=
    fun _ hj => (Shared.connected_iff hl hj).mpr (through_thirty_two hl hu)
  exact ⟨Shared.uniform_of_separated hl le_rfl (hs _ le_rfl),hs⟩

end RankCompetition.NR01.Public
