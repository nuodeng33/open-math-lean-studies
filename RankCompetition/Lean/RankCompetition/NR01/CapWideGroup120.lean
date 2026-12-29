module

public import RankCompetition.NR01.CapOrders
public import RankCompetition.NR01.CapWideCase120
public import RankCompetition.NR01.CapWideCase121
public import RankCompetition.NR01.CapWideCase122
public import RankCompetition.NR01.CapWideCase123
public import RankCompetition.NR01.CapWideCase124
public import RankCompetition.NR01.CapWideCase125
public import RankCompetition.NR01.CapWideCase126
public import RankCompetition.NR01.CapWideCase127
public import RankCompetition.NR01.CapWideCase128
public import RankCompetition.NR01.CapWideCase129

/-!
Certified two-coordinate exclusions for rows 120 through 129.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

theorem band120 : Rows42 120 130 :=
  (Rows42.merge (k := 125)
    (Rows42.merge (k := 122)
    (Rows42.merge (k := 121)
    (Rows42.single Row120.closed)
    (Rows42.single Row121.closed))
    (Rows42.merge (k := 123)
    (Rows42.single Row122.closed)
    (Rows42.merge (k := 124)
    (Rows42.single Row123.closed)
    (Rows42.single Row124.closed))))
    (Rows42.merge (k := 127)
    (Rows42.merge (k := 126)
    (Rows42.single Row125.closed)
    (Rows42.single Row126.closed))
    (Rows42.merge (k := 128)
    (Rows42.single Row127.closed)
    (Rows42.merge (k := 129)
    (Rows42.single Row128.closed)
    (Rows42.single Row129.closed)))))

end RankCompetition.NR01.Odd.Ten.Verify
