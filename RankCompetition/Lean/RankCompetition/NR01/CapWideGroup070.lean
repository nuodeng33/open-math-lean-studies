module

public import RankCompetition.NR01.CapOrders
public import RankCompetition.NR01.CapWideCase070
public import RankCompetition.NR01.CapWideCase071
public import RankCompetition.NR01.CapWideCase072
public import RankCompetition.NR01.CapWideCase073
public import RankCompetition.NR01.CapWideCase074
public import RankCompetition.NR01.CapWideCase075
public import RankCompetition.NR01.CapWideCase076
public import RankCompetition.NR01.CapWideCase077
public import RankCompetition.NR01.CapWideCase078
public import RankCompetition.NR01.CapWideCase079

/-!
Certified two-coordinate exclusions for rows 70 through 79.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

theorem band070 : Rows42 70 80 :=
  (Rows42.merge (k := 75)
    (Rows42.merge (k := 72)
    (Rows42.merge (k := 71)
    (Rows42.single Row070.closed)
    (Rows42.single Row071.closed))
    (Rows42.merge (k := 73)
    (Rows42.single Row072.closed)
    (Rows42.merge (k := 74)
    (Rows42.single Row073.closed)
    (Rows42.single Row074.closed))))
    (Rows42.merge (k := 77)
    (Rows42.merge (k := 76)
    (Rows42.single Row075.closed)
    (Rows42.single Row076.closed))
    (Rows42.merge (k := 78)
    (Rows42.single Row077.closed)
    (Rows42.merge (k := 79)
    (Rows42.single Row078.closed)
    (Rows42.single Row079.closed)))))

end RankCompetition.NR01.Odd.Ten.Verify
