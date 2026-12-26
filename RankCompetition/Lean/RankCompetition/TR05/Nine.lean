import RankCompetition.TR05.Certified
import RankCompetition.TR05.Bounded3
import RankCompetition.TR05.Bounded4
import RankCompetition.TR05.Bounded5
import RankCompetition.TR05.Seed2_2_2_2_2_2_9

/-!
Answer to TR-05 at ranks up to nine in every order. In orders at least
six a single checked binary determinant suffices. Lower orders use the
necessary ambient count and complete tables on sorted shapes.
-/

set_option autoImplicit false
noncomputable section
open NLA.Statements.TR06
open RankCompetition.TR05.Radix
namespace RankCompetition.TR05

variable {d r : ℕ} {n : Fin d → ℕ}

theorem many_modes (hd : 6 ≤ d) (hn : ∀ i, 2 ≤ n i)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r) (hk : r ≤ 9) :
    InfiniteMean n r := by
  refine certified (by omega) hn hr hg Seed2_2_2_2_2_2_9.rank
    (Fin.castLEEmb hd) ?_ hk
  have he : ∀ i : Fin 6, ![2,2,2,2,2,2] i = (2:ℕ) := by decide
  intro i
  rw [he]
  exact hn _

theorem via_table (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (hk : r ≤ 9)
    (hs : ∀ i, n i < r) {rows : Table d} (hl : complete rows 9 = true)
    (ht : ∀ p ∈ rows, Ranked p.1 p.2) : InfiniteMean n r := by
  obtain ⟨m,σ,⟨k,hw,hk'⟩,he⟩ := complete_sound hl ht n hn hk hs (ambient hd hn hr hg)
  exact certified hd hn hr hg hw σ he hk'

/-- Ordinary divergence in every format through rank nine, using only
the original generic complex identifiability hypothesis. -/
theorem through_nine (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r) (hk : r ≤ 9) :
    InfiniteMean n r := by
  by_cases hl : ∃ i, r ≤ n i
  · obtain ⟨i,hi⟩ := hl
    exact one_large hd hn hr hg i hi
  push Not at hl
  by_cases h : 6 ≤ d
  · exact many_modes h hn hr hg hk
  have e : d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases e with rfl | rfl | rfl
  · exact via_table hd hn hr hg hk hl Order3.checked Order3.valid
  · exact via_table hd hn hr hg hk hl Order4.checked Order4.valid
  · exact via_table hd hn hr hg hk hl Order5.checked Order5.valid

theorem through_nine_dichotomy (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r) (hk : r ≤ 9) :
    InfiniteMean n r ∧ FiniteAngularMean n r :=
  ⟨through_nine hd hn hr hg hk,Pair.angular hd hn hr hg⟩

end RankCompetition.TR05
