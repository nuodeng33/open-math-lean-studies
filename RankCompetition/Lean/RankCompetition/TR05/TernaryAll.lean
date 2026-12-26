import RankCompetition.TR05.BandLarge
import RankCompetition.TR05.BandLow
import RankCompetition.TR05.BandMiddle
import RankCompetition.TR05.AxisRange
import RankCompetition.TR05.Nine
import RankCompetition.TR05.HighFormats

/-!
Unconditional ranges under the original generic complex
identifiability hypothesis. The order is arbitrary for sizes two and
three, including mixed dimension vectors and every admissible rank.
-/

set_option autoImplicit false
noncomputable section

open NLA.Statements.TR06 NLA.TR06.Segre Finset
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
namespace RankCompetition.TR05

variable {d r : ℕ} {n : Fin d → ℕ} {p : Entry n}

open Confluence.Band Confluence.Band.Search

theorem reached (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (hc : Reached n r) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  rcases hc with hl|⟨i,hi⟩|h|⟨m,k,σ,hk,he,hr'⟩
  · exact through_nine_dichotomy hd hn hr hg hl
  · exact one_large_dichotomy hd hn hr hg i hi
  · exact routed hd hn hr hg h
  exact ⟨certified hd hn hr hg hk σ he hr',Pair.angular hd hn hr hg⟩

theorem order_range (hd : 14 ≤ d) (hn : ∀ i, 2 ≤ n i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (hu : ∀ i, n i ≤ d+2) :
    InfiniteMean n r ∧ FiniteAngularMean n r :=
  high_formats (by omega) hn hr hg (large hd hn hu (high_binary_count d hd))

theorem five_range (hd : 8 ≤ d) (hn : ∀ i, 2 ≤ n i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (hu : ∀ i, n i ≤ 5) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  by_cases ht : 14 ≤ d
  · exact order_range ht hn hr hg (fun i => (hu i).trans (by omega))
  have hc : supported 5 ([] : Radix.Table d) = true := by
    interval_cases d
    · exact checked8
    · exact checked9
    · exact checked10
    · exact checked11
    · exact checked12
    exact checked13
  exact reached (by omega) hn hr hg
    (alternatives (by simp) hc hn hu (ambient (by omega) hn hr hg))

theorem ternary_all (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (hu : ∀ i, n i ≤ 3) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  by_cases ht : 8 ≤ d
  · exact five_range ht hn hr hg (fun i => (hu i).trans (by decide))
  apply reached hd hn hr hg
  have ha := ambient hd hn hr hg
  interval_cases d
  · exact alternatives (by simp) checked3 hn hu ha
  · exact alternatives (by simp) checked4 hn hu ha
  · exact alternatives valid5 checked5 hn hu ha
  · exact alternatives valid6 checked6 hn hu ha
  exact alternatives valid7 checked7 hn hu ha

end RankCompetition.TR05
