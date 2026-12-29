module

public import RankCompetition.NR01.CapOrders
public import RankCompetition.NR01.CapWideCase090
public import RankCompetition.NR01.CapWideCase091
public import RankCompetition.NR01.CapWideCase092
public import RankCompetition.NR01.CapWideCase093
public import RankCompetition.NR01.CapWideCase094
public import RankCompetition.NR01.CapWideCase095
public import RankCompetition.NR01.CapWideCase096
public import RankCompetition.NR01.CapWideCase097
public import RankCompetition.NR01.CapWideCase098
public import RankCompetition.NR01.CapWideCase099

/-!
Certified two-coordinate exclusions for rows 90 through 99.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

theorem band090 : Rows42 90 100 :=
  (Rows42.merge (k := 95)
    (Rows42.merge (k := 92)
    (Rows42.merge (k := 91)
    (Rows42.single Row090.closed)
    (Rows42.single Row091.closed))
    (Rows42.merge (k := 93)
    (Rows42.single Row092.closed)
    (Rows42.merge (k := 94)
    (Rows42.single Row093.closed)
    (Rows42.single Row094.closed))))
    (Rows42.merge (k := 97)
    (Rows42.merge (k := 96)
    (Rows42.single Row095.closed)
    (Rows42.single Row096.closed))
    (Rows42.merge (k := 98)
    (Rows42.single Row097.closed)
    (Rows42.merge (k := 99)
    (Rows42.single Row098.closed)
    (Rows42.single Row099.closed)))))

end RankCompetition.NR01.Odd.Ten.Verify
