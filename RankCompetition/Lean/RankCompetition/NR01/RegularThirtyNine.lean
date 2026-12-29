module

public import RankCompetition.NR01.RegularForty
public import RankCompetition.NR01.CapThirtyNine
public import RankCompetition.NR01.GaleTenFull39

/-!
The exact real rank and its stability consequences for orders 39 through 48.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Public

open Odd.Ten Real
variable {n : ℕ}

theorem thirty_nine_exact : Exact 39 11 :=
  Verify.exact39_of_rows Fast.certified Verify.covered40 Verify.Triples.all_completed

theorem from_thirty_nine (hl : 39 ≤ n) (hu : n ≤ 48) : Exact n 11 := by
  rcases hl.eq_or_lt with he|he
  · subst n
    exact thirty_nine_exact
  exact from_forty (by omega) hu

theorem rank_thirty_nine_to_forty_eight (hl : 39 ≤ n) (hu : n ≤ 48) :
    IsLeast {s : ℕ | ∃ (W : Fin n → Fin s → ℝ) (H : Fin s → Fin n → ℝ),
      (∀ i a, 0 ≤ W i a) ∧ (∀ a j, 0 ≤ H a j) ∧
      ∀ i j : Fin n, cos (π/n) - cos ((2*(i.val:ℝ)+1-2*j.val)*π/n) =
        ∑ a, W i a * H a j} 11 :=
  exact_iff_cosine.mp (from_thirty_nine hl hu)

theorem competition_thirty_nine (hl : 39 ≤ n) (hu : n ≤ 48) :
    Shared.Uniform n 9 ∧ Shared.Uniform n 10 ∧
    ∀ j : ℕ, 1 ≤ j → Shared.Separated n j 10 := by
  have hv : prediction n = 11 := by interval_cases n <;> decide
  have he : Exact n (prediction n) := hv.symm ▸ from_thirty_nine hl hu
  have h : ∀ j : ℕ, 1 ≤ j → Shared.Separated n j (prediction n-1) :=
    fun _ hj => (Shared.connected_iff (by omega) hj).mpr he
  have ht := Shared.uniform_two_less (by omega) he
  have hs := Shared.uniform_of_separated (by omega) le_rfl (h _ le_rfl)
  rw [hv] at h ht hs
  exact ⟨ht,hs,h⟩

end RankCompetition.NR01.Public
