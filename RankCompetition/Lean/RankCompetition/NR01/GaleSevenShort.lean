module

public import RankCompetition.NR01.GaleEightBase
public import RankCompetition.NR01.OddDual

/-!
The smaller of the two lifts is at most four-dimensional in both small widths. The certificate may therefore be applied to arbitrary real factors.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Small

open RankCompetition.NR01.Odd

variable {n m : ℕ} [NeZero n]

theorem shorter (hn : Viable n m) (h : Factors (slack n) m) :
    ∃ q : Pair n m, finrank ℝ q.dir ≤ 4 := by
  have h3 : 3 ≤ n := (by decide : 3 ≤ 13).trans hn.size
  obtain ⟨p⟩ := Pair.of_factors h3 h
  have hd := p.dimension_sum h3
  have hm : m ≤ 8 := by unfold Viable at hn;omega
  by_cases h₁ : finrank ℝ p.dir ≤ 4
  · exact ⟨p,h₁⟩
  exact ⟨p.flip,by omega⟩

theorem bound_of_small (hn : Viable n m)
    (hc : ∀ q : Pair n m, finrank ℝ q.dir ≤ 4 → Evidence n m)
    (hz : ¬Evidence n m) {r : ℕ} (h : Factors (slack n) r) : m+1 ≤ r := by
  by_contra! hd
  obtain ⟨q,hq⟩ := shorter hn (h.pad (s:=m) (by omega))
  exact hz (hc q hq)

end RankCompetition.NR01.Gale.Small
