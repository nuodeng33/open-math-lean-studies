import RankCompetition.TR05.TernaryAll
import RankCompetition.TR05.FourChecks

/-!
The mixed certificates extend the all-order result to modes
of size four. A successful split, a certified collision and the
analytic ranges all terminate at the original mean statement.
-/

set_option autoImplicit false
noncomputable section

open NLA.Statements.TR06 NLA.TR06.Segre Finset
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
namespace RankCompetition.TR05

variable {d r : ℕ} {n : Fin d → ℕ} {p : Entry n}

open Confluence Pair.Block Radix.Doubles

theorem from_mixed (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r)
    (hs : WorksAt n univ ((r+1)/2)) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  let p : Entry n := fun j => ⟨0,by have := hn j;omega⟩
  let P := Fin (r/2)
  let Y := Fin (r%2)
  let e : P ⊕ P ⊕ Y ≃ Fin r :=
    Fintype.equivFinOfCardEq (by simp only [P,Y,Fintype.card_sum,Fintype.card_fin]; omega)
  let f : P ⊕ Y ≃ Fin ((r+1)/2) :=
    Fintype.equivFinOfCardEq (by simp only [P,Y,Fintype.card_sum,Fintype.card_fin]; omega)
  have hp : (univ : Finset P).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨y,hy⟩ := (hs p).good f
  obtain ⟨x,hx⟩ := unrestricted_tangents p (by omega) (fun i => lt_of_lt_of_le
    (by decide : 0 < 2) (hn i)) hr hg
  obtain ⟨i,_,z,hz⟩ := one_pair (chart p univ) hp
    (ordinary_injective e (chart p univ) x hx) hy
  obtain ⟨a,b,w,hab,ht,hw⟩ := slot_test e i z hz
  exact ⟨Pair.infinite_of_test hd hn hr hg hab ht hw,Pair.angular hd hn hr hg⟩

theorem from_checked (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (hc : Radix.Doubles.Reached n r) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  rcases hc with hl|⟨i,hi⟩|h|⟨m,k,σ,hk,he,hr'⟩
  · exact through_nine_dichotomy hd hn hr hg hl
  · exact one_large_dichotomy hd hn hr hg i hi
  · exact from_mixed hd hn hr hg h
  exact ⟨certified hd hn hr hg hk σ he hr',Pair.angular hd hn hr hg⟩

/-- Every mixture of the sizes 2, 3 and 4 in every order, at all
admissible ranks, with the induced volume of the tensor image. -/
theorem four_all (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (hu : ∀ i, n i ≤ 4) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  by_cases ht : 8 ≤ d
  · exact five_range ht hn hr hg (fun i => (hu i).trans (by decide))
  apply from_checked hd hn hr hg
  have ha := ambient hd hn hr hg
  interval_cases d
  · exact resolve (by simp) checked3 hn hu ha
  · exact resolve valid4 checked4 hn hu ha
  · exact resolve valid5 checked5 hn hu ha
  · exact resolve valid6 checked6 hn hu ha
  exact resolve valid7 checked7 hn hu ha

end RankCompetition.TR05
