module

public import RankCompetition.NR01.CapOrders
public import RankCompetition.NR01.CapWideCase000
public import RankCompetition.NR01.CapWideCase001
public import RankCompetition.NR01.CapWideCase002
public import RankCompetition.NR01.CapWideCase003
public import RankCompetition.NR01.CapWideCase004
public import RankCompetition.NR01.CapWideCase005
public import RankCompetition.NR01.CapWideCase006
public import RankCompetition.NR01.CapWideCase007
public import RankCompetition.NR01.CapWideCase008
public import RankCompetition.NR01.CapWideCase009

/-!
Certified two-coordinate exclusions for rows 0 through 9.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

theorem band000 : Rows42 0 10 :=
  (Rows42.merge (k := 5)
    (Rows42.merge (k := 2)
    (Rows42.merge (k := 1)
    (Rows42.single Row000.closed)
    (Rows42.single Row001.closed))
    (Rows42.merge (k := 3)
    (Rows42.single Row002.closed)
    (Rows42.merge (k := 4)
    (Rows42.single Row003.closed)
    (Rows42.single Row004.closed))))
    (Rows42.merge (k := 7)
    (Rows42.merge (k := 6)
    (Rows42.single Row005.closed)
    (Rows42.single Row006.closed))
    (Rows42.merge (k := 8)
    (Rows42.single Row007.closed)
    (Rows42.merge (k := 9)
    (Rows42.single Row008.closed)
    (Rows42.single Row009.closed)))))

end RankCompetition.NR01.Odd.Ten.Verify
