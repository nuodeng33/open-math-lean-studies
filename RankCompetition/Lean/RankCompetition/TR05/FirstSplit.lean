import RankCompetition.TR05.ThreePlanes
import RankCompetition.TR05.BundleRemainder

/-!
For order at least twelve a single inequality involving the largest
mode controls all the subsequent divisions. The sufficient room test
is independent of rank, and it also applies in order four.
-/

set_option autoImplicit false
noncomputable section

open NLA.Statements.TR06 NLA.TR06.Segre Finset
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
namespace RankCompetition.TR05

variable {d r : ℕ} {n : Fin d → ℕ} {p : Entry n}

open Confluence.Band Bundles

variable {i : Fin d}

theorem split_count (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (i : Fin d) :
    r*(n i + height n (univ.erase i)) ≤ n i*size n (univ.erase i) := by
  have hp : n i + height n (univ.erase i) = 1 + ∑ j, (n j-1) := by
    have := hn i
    unfold height
    rw [← add_sum_erase _ _ (mem_univ i)]
    omega
  have hm : n i * size n (univ.erase i) = ∏ j, n j :=
    mul_prod_erase _ _ (mem_univ i)
  rw [hp,hm]
  exact ambient hd hn hr hg

theorem first_split (hd : 12 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (hi : ∀ j, n j ≤ n i)
    (hb : Pay (n i) (height n (univ.erase i)) (size n (univ.erase i)) r) :
    InfiniteMean n r ∧ FiniteAngularMean n r :=
  from_mixed (by omega) hn hr hg
    (automatic hd hn hr hi (split_count (by omega) hn hr hg i) hb)

theorem room_split (hd : d = 4 ∨ 12 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (hi : ∀ j, n j ≤ n i)
    (hc : let h := height n (univ.erase i); 4*h*(n i+h) ≤ size n (univ.erase i)) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  have ha := split_count (by omega) hn hr hg i
  rcases hd with hd | hd
  · exact from_mixed (by omega) hn hr hg (four_axis hd hn hr hi ha hc)
  have hu := hn i
  have he : (univ.erase i).card+1 = d := by simpa using card_erase_add_one (mem_univ i)
  have hh := tall hn (univ.erase i)
  exact first_split hd hn hr hg hi (pay_of_room hr (by omega) (by omega) ha hc)

/-- A possible exception has to be close to the last admissible rank
even when the dimensions have arbitrarily different sizes. -/
theorem narrow_exception (hd : 12 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (hi : ∀ j, n j ≤ n i) (hf : ¬ InfiniteMean n r) :
    let h := height n (univ.erase i)
    let M := size n (univ.erase i)
    n i < r ∧ M < 4*h*(n i+h) ∧ r*(n i+h) ≤ n i*M ∧
      n i*M < r*(n i+h) + 2*h*n i := by
  have hu := hn i
  have he : (univ.erase i).card+1 = d := by simpa using card_erase_add_one (mem_univ i)
  have hh := tall hn (univ.erase i)
  refine ⟨lt_of_not_ge fun h => hf (one_large (by omega) hn hr hg i h),
    lt_of_not_ge fun h => hf (room_split (.inr hd) hn hr hg hi h).1,
    split_count (by omega) hn hr hg i,lt_of_not_ge fun h => ?_⟩
  exact hf (first_split hd hn hr hg hi (pay_of_gap (by omega) (by omega) h)).1

end RankCompetition.TR05
