module

public import RankCompetition.NR01.GaleSweepFull
public import RankCompetition.NR01.GaleSweepBlock000
public import RankCompetition.NR01.GaleSweepBlock012
public import RankCompetition.NR01.GaleSweepBlock024
public import RankCompetition.NR01.GaleSweepBlock036
public import RankCompetition.NR01.GaleSweepBlock048
public import RankCompetition.NR01.GaleSweepBlock060
public import RankCompetition.NR01.GaleSweepBlock072
public import RankCompetition.NR01.GaleSweepBlock084
public import RankCompetition.NR01.GaleSweepBlock096
public import RankCompetition.NR01.GaleSweepBlock108
public import RankCompetition.NR01.GaleSweepBlock120
public import RankCompetition.NR01.GaleSweepBlock132
public import RankCompetition.NR01.GaleSweepBlock144
public import RankCompetition.NR01.GaleSweepBlock156
public import RankCompetition.NR01.GaleSweepBlock168
public import RankCompetition.NR01.GaleSweepBlock180
public import RankCompetition.NR01.GaleSweepBlock192
public import RankCompetition.NR01.GaleSweepBlock204
public import RankCompetition.NR01.GaleSweepBlock216
public import RankCompetition.NR01.GaleSweepBlock228
public import RankCompetition.NR01.GaleSweepBlock240
public import RankCompetition.NR01.GaleSweepBlock252
public import RankCompetition.NR01.GaleSweepBlock264

/-!
The 276 intervals of length one exhaust the possible boards. The rank bounds refer to the original slack matrix with unrestricted real nonnegative factors.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Sweep

theorem all_rosters : Excluded 0 276 :=
  (Excluded.join (v := 132)
    (Excluded.join (v := 60)
    (Excluded.join (v := 24)
    (Excluded.join (v := 12)
    interval000
    interval012)
    (Excluded.join (v := 36)
    interval024
    (Excluded.join (v := 48)
    interval036
    interval048)))
    (Excluded.join (v := 96)
    (Excluded.join (v := 72)
    interval060
    (Excluded.join (v := 84)
    interval072
    interval084))
    (Excluded.join (v := 108)
    interval096
    (Excluded.join (v := 120)
    interval108
    interval120))))
    (Excluded.join (v := 204)
    (Excluded.join (v := 168)
    (Excluded.join (v := 144)
    interval132
    (Excluded.join (v := 156)
    interval144
    interval156))
    (Excluded.join (v := 180)
    interval168
    (Excluded.join (v := 192)
    interval180
    interval192)))
    (Excluded.join (v := 240)
    (Excluded.join (v := 216)
    interval204
    (Excluded.join (v := 228)
    interval216
    interval228))
    (Excluded.join (v := 252)
    interval240
    (Excluded.join (v := 264)
    interval252
    interval264)))))

variable {n r : ℕ}

/-- The lower bound does not need any upper cutoff on the number of vertices. -/
theorem at_least_ten (hn : 25 ≤ n) (h : Factors (slack n) r) : 10 ≤ r :=
  ten_lower all_rosters hn h

theorem ten (hl : 25 ≤ n) (hu : n ≤ 32) : Exact n 10 :=
  ten_exact all_rosters hl hu

theorem predicted (hl : 25 ≤ n) (hu : n ≤ 32) : Exact n (prediction n) := by
  rw [ten_prediction hl hu]
  exact ten hl hu

end RankCompetition.NR01.Gale.Sweep
