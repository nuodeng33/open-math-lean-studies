module

public import RankCompetition.NR01.GaleSweepInterval
public import RankCompetition.NR01.GaleSweepApply
public import RankCompetition.NR01.Upper

/-!
The full finite exclusion would give the sharp lower bound for every size from 25 on. The matching upper bound ten is used only through order 32.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Sweep

variable {n r : ℕ}

theorem no_nine (h : Excluded 0 276) (hn : 25 ≤ n)
    (hp : Factors (slack n) 9) : False := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨p,L,X,H,A⟩ := routes hn hp
  exact h p (Nat.zero_le _) p.isLt L X H A

theorem ten_lower (h : Excluded 0 276) (hn : 25 ≤ n)
    (hp : Factors (slack n) r) : 10 ≤ r := by
  by_contra! h'
  exact no_nine h hn (hp.pad (s:=9) (by omega))

theorem ten_prediction (hl : 25 ≤ n) (hr : n ≤ 32) : prediction n = 10 := by
  interval_cases n <;> decide

theorem ten_exact (h : Excluded 0 276) (hl : 25 ≤ n) (hr : n ≤ 32) : Exact n 10 := by
  have hu := upper n (by omega)
  rw [ten_prediction hl hr] at hu
  exact ⟨hu,fun _ h' => ten_lower h hl h'⟩

end RankCompetition.NR01.Gale.Sweep
