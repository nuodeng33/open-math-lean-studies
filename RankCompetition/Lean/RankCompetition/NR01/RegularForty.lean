module

public import RankCompetition.NR01.CapSmallAll
public import RankCompetition.NR01.CapWideAll
public import RankCompetition.NR01.TransferTenComplete
public import RankCompetition.NR01.RegularInitial

/-!
The exact real rank and its stability consequences for orders 40 through 48.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Public

open Odd.Ten Real
variable {n : ℕ}

theorem forty_exact : Exact 40 11 :=
  Verify.exact40_of_rows Fast.certified Verify.covered40 Verify.covered42

theorem from_forty (hl : 40 ≤ n) (hu : n ≤ 48) : Exact n 11 := by
  rcases hl.eq_or_lt with he|he
  · subst n
    exact forty_exact
  have h := eleven_prediction (show 41 ≤ n by omega) hu
  rwa [show prediction n = 11 by interval_cases n <;> decide] at h

theorem rank_forty_to_forty_eight (hl : 40 ≤ n) (hu : n ≤ 48) :
    IsLeast {s : ℕ | ∃ (W : Fin n → Fin s → ℝ) (H : Fin s → Fin n → ℝ),
      (∀ i a, 0 ≤ W i a) ∧ (∀ a j, 0 ≤ H a j) ∧
      ∀ i j : Fin n, cos (π/n) - cos ((2*(i.val:ℝ)+1-2*j.val)*π/n) =
        ∑ a, W i a * H a j} 11 :=
  exact_iff_cosine.mp (from_forty hl hu)

theorem competition_forty (hl : 40 ≤ n) (hu : n ≤ 48) :
    Shared.Uniform n 9 ∧ Shared.Uniform n 10 ∧
    ∀ j : ℕ, 1 ≤ j → Shared.Separated n j 10 := by
  have hv : prediction n = 11 := by interval_cases n <;> decide
  have he : Exact n (prediction n) := hv.symm ▸ from_forty hl hu
  have h : ∀ j : ℕ, 1 ≤ j → Shared.Separated n j (prediction n-1) :=
    fun _ hj => (Shared.connected_iff (by omega) hj).mpr he
  have ht := Shared.uniform_two_less (by omega) he
  have hs := Shared.uniform_of_separated (by omega) le_rfl (h _ le_rfl)
  rw [hv] at h ht hs
  exact ⟨ht,hs,h⟩

end RankCompetition.NR01.Public
