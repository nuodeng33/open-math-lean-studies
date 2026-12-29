module

public import RankCompetition.NR01.GaleSevenShort
public import RankCompetition.NR01.GaleSevenCheck
public import RankCompetition.NR01.GaleEightClass
public import RankCompetition.NR01.GaleEightGeometry
public import RankCompetition.NR01.GaleEightSeven
public import RankCompetition.NR01.SubsetMenu

/-!
The bound for every order above twelve follows from all possible four-dimensional projection data. Combine it with the existing constructions for the interval through sixteen.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Small

variable {n r : ℕ}

theorem exclude_seven [NeZero n] (hn : 13 ≤ n) : ¬ Evidence n 7 := by
  intro h
  obtain ⟨i,hi,ho⟩ := classify (by decide : 7 = 7 ∨ 7 = 8) hn complete7 h
  exact blocked7 hn hi ho

theorem at_least_eight (hn : 13 ≤ n) (h : Factors (slack n) r) : 8 ≤ r := by
  let _ : NeZero n := ⟨by omega⟩
  have hv : Viable n 7 := Or.inl ⟨rfl,hn⟩
  exact bound_of_small hv (fun p hd => of_four p hv hd) (exclude_seven hn) h

theorem eight_exact (hl : 13 ≤ n) (hu : n ≤ 16) : Exact n 8 := by
  have h := upper n (by omega)
  rw [show prediction n = 8 by interval_cases n <;> decide] at h
  exact ⟨h,fun _ ha => at_least_eight hl ha⟩

theorem through_sixteen (hl : 3 ≤ n) (hu : n ≤ 16) : Exact n (prediction n) := by
  by_cases h : n ≤ 12
  · exact Restriction.small_cases hl (.inl h)
  have h₁ : 13 ≤ n := by omega
  rw [show prediction n = 8 by interval_cases n <;> decide]
  exact eight_exact h₁ hu

end RankCompetition.NR01.Gale.Small
