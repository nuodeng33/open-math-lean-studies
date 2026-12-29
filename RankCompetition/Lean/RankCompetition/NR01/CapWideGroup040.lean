module

public import RankCompetition.NR01.CapOrders
public import RankCompetition.NR01.CapWideCase040
public import RankCompetition.NR01.CapWideCase041
public import RankCompetition.NR01.CapWideCase042
public import RankCompetition.NR01.CapWideCase043
public import RankCompetition.NR01.CapWideCase044
public import RankCompetition.NR01.CapWideCase045
public import RankCompetition.NR01.CapWideCase046
public import RankCompetition.NR01.CapWideCase047
public import RankCompetition.NR01.CapWideCase048
public import RankCompetition.NR01.CapWideCase049

/-!
Certified two-coordinate exclusions for rows 40 through 49.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

theorem band040 : Rows42 40 50 :=
  (Rows42.merge (k := 45)
    (Rows42.merge (k := 42)
    (Rows42.merge (k := 41)
    (Rows42.single Row040.closed)
    (Rows42.single Row041.closed))
    (Rows42.merge (k := 43)
    (Rows42.single Row042.closed)
    (Rows42.merge (k := 44)
    (Rows42.single Row043.closed)
    (Rows42.single Row044.closed))))
    (Rows42.merge (k := 47)
    (Rows42.merge (k := 46)
    (Rows42.single Row045.closed)
    (Rows42.single Row046.closed))
    (Rows42.merge (k := 48)
    (Rows42.single Row047.closed)
    (Rows42.merge (k := 49)
    (Rows42.single Row048.closed)
    (Rows42.single Row049.closed)))))

end RankCompetition.NR01.Odd.Ten.Verify
