module

public import RankCompetition.NR01.CapOrders
public import RankCompetition.NR01.CapWideCase110
public import RankCompetition.NR01.CapWideCase111
public import RankCompetition.NR01.CapWideCase112
public import RankCompetition.NR01.CapWideCase113
public import RankCompetition.NR01.CapWideCase114
public import RankCompetition.NR01.CapWideCase115
public import RankCompetition.NR01.CapWideCase116
public import RankCompetition.NR01.CapWideCase117
public import RankCompetition.NR01.CapWideCase118
public import RankCompetition.NR01.CapWideCase119

/-!
Certified two-coordinate exclusions for rows 110 through 119.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

theorem band110 : Rows42 110 120 :=
  (Rows42.merge (k := 115)
    (Rows42.merge (k := 112)
    (Rows42.merge (k := 111)
    (Rows42.single Row110.closed)
    (Rows42.single Row111.closed))
    (Rows42.merge (k := 113)
    (Rows42.single Row112.closed)
    (Rows42.merge (k := 114)
    (Rows42.single Row113.closed)
    (Rows42.single Row114.closed))))
    (Rows42.merge (k := 117)
    (Rows42.merge (k := 116)
    (Rows42.single Row115.closed)
    (Rows42.single Row116.closed))
    (Rows42.merge (k := 118)
    (Rows42.single Row117.closed)
    (Rows42.merge (k := 119)
    (Rows42.single Row118.closed)
    (Rows42.single Row119.closed)))))

end RankCompetition.NR01.Odd.Ten.Verify
