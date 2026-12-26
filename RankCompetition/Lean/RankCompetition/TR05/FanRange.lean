import RankCompetition.TR05.FanEnd
import RankCompetition.TR05.FanScale

/-!
There is no upper bound on the largest mode in either result.
Only the other mode sizes enter. In the second result the exceptional
mode can be nominated without comparing it to the remaining modes.
-/

set_option autoImplicit false
noncomputable section

open NLA.Statements.TR06 NLA.TR06.Segre Finset
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
namespace RankCompetition.TR05

variable {d r : ℕ} {n : Fin d → ℕ} {p : Entry n}

open Confluence.Band Bundles

theorem fan_height (hn : ∀ j, 2 ≤ n j) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (i : Fin d) (hi : ∀ j, n j ≤ n i)
    {k : ℕ} (hd : 168*k+225 ≤ d) (ht : height n (univ.erase i) ≤ 2^k) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  have hc : (univ.erase i).card+1 = d := by simpa using card_erase_add_one (mem_univ i)
  have hh := tall hn (univ.erase i)
  exact fan_binary (by omega) hn hr hg i hi (by omega) (Fan.scale (by omega) ht)

theorem one_unbounded (hn : ∀ j, 2 ≤ n j) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (i : Fin d)
    {l : ℕ} (hd : 2241+336*l ≤ d) (hb : ∀ j, j ≠ i → n j ≤ 2^l+1) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  obtain ⟨u,_,hm⟩ := exists_max_image univ n ⟨i,mem_univ _⟩
  have hu : ∀ j, n j ≤ n u := fun j => hm j (mem_univ _)
  have ht (j) (hj : j ≠ u) : n j ≤ 2^l+1 := by
    by_cases he : u=i
    · exact hb j (fun e => hj (e.trans he.symm))
    exact (hu j).trans (hb u he)
  exact fan_height hn hr hg u hu (by omega) (Fan.tail_bound ht hd)

end RankCompetition.TR05
