module

public import RankCompetition.NR01.GaleEightOrdinary
public import RankCompetition.NR01.GaleEightSpecial
public import RankCompetition.NR01.GaleEightCensus
public import RankCompetition.NR01.GaleEightClass
public import RankCompetition.NR01.GaleEightGeometry
public import RankCompetition.NR01.GaleSevenShort
public import RankCompetition.NR01.Upper

/-! The factorization width is at least nine starting at seventeen.
For orders seventeen through twenty-four the construction has exactly
this width. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Small

variable {n r : ℕ}

theorem blocked8 [NeZero n] (hn : 17 ≤ n) {i : ℕ} (hi : i < 15) :
    ¬ Occurs n 8 (book8 i) := by
  interval_cases i
  · exact EightTest.C00.excluded hn
  · exact EightTest.C01.excluded hn
  · exact EightTest.C02.excluded hn
  · exact EightTest.C03.excluded hn
  · exact EightTest.C04.excluded hn
  · exact EightTest.C05.excluded hn
  · exact EightTest.C06.excluded hn
  · exact EightTest.C07.excluded hn
  · exact EightTest.C08.excluded hn
  · exact EightTest.C09.excluded hn
  · exact EightTest.C10.excluded hn
  · exact EightTest.C11.excluded hn
  · exact EightTest.C12.excluded hn
  · exact EightTest.C13.excluded hn
  · exact EightTest.C14.excluded hn

theorem exclude_eight [NeZero n] (hn : 17 ≤ n) : ¬ Evidence n 8 := by
  intro h
  obtain ⟨i,hi,ho⟩ := classify (by decide : 8 = 7 ∨ 8 = 8) hn complete8 h
  exact blocked8 hn hi ho

theorem at_least_nine (hn : 17 ≤ n) (h : Factors (slack n) r) : 9 ≤ r := by
  let _ : NeZero n := ⟨by omega⟩
  have hv : Viable n 8 := Or.inr ⟨rfl,hn⟩
  exact bound_of_small hv (fun p hd => of_four p hv hd) (exclude_eight hn) h

theorem nine_prediction (hl : 17 ≤ n) (hu : n ≤ 24) : prediction n = 9 := by
  interval_cases n <;> decide

theorem nine_exact (hl : 17 ≤ n) (hu : n ≤ 24) : Exact n 9 := by
  have h := upper n (by omega)
  rw [nine_prediction hl hu] at h
  exact ⟨h,fun _ ha => at_least_nine hl ha⟩

end RankCompetition.NR01.Gale.Small
