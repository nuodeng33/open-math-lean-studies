module

public import RankCompetition.NR01.CapOrders
public import RankCompetition.NR01.CapWideCase080
public import RankCompetition.NR01.CapWideCase081
public import RankCompetition.NR01.CapWideCase082
public import RankCompetition.NR01.CapWideCase083
public import RankCompetition.NR01.CapWideCase084
public import RankCompetition.NR01.CapWideCase085
public import RankCompetition.NR01.CapWideCase086
public import RankCompetition.NR01.CapWideCase087
public import RankCompetition.NR01.CapWideCase088
public import RankCompetition.NR01.CapWideCase089

/-!
Certified two-coordinate exclusions for rows 80 through 89.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

theorem band080 : Rows42 80 90 :=
  (Rows42.merge (k := 85)
    (Rows42.merge (k := 82)
    (Rows42.merge (k := 81)
    (Rows42.single Row080.closed)
    (Rows42.single Row081.closed))
    (Rows42.merge (k := 83)
    (Rows42.single Row082.closed)
    (Rows42.merge (k := 84)
    (Rows42.single Row083.closed)
    (Rows42.single Row084.closed))))
    (Rows42.merge (k := 87)
    (Rows42.merge (k := 86)
    (Rows42.single Row085.closed)
    (Rows42.single Row086.closed))
    (Rows42.merge (k := 88)
    (Rows42.single Row087.closed)
    (Rows42.merge (k := 89)
    (Rows42.single Row088.closed)
    (Rows42.single Row089.closed)))))

end RankCompetition.NR01.Odd.Ten.Verify
