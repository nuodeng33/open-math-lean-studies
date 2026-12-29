module

public import RankCompetition.NR01.CapOrders
public import RankCompetition.NR01.CapWideCase050
public import RankCompetition.NR01.CapWideCase051
public import RankCompetition.NR01.CapWideCase052
public import RankCompetition.NR01.CapWideCase053
public import RankCompetition.NR01.CapWideCase054
public import RankCompetition.NR01.CapWideCase055
public import RankCompetition.NR01.CapWideCase056
public import RankCompetition.NR01.CapWideCase057
public import RankCompetition.NR01.CapWideCase058
public import RankCompetition.NR01.CapWideCase059

/-!
Certified two-coordinate exclusions for rows 50 through 59.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

theorem band050 : Rows42 50 60 :=
  (Rows42.merge (k := 55)
    (Rows42.merge (k := 52)
    (Rows42.merge (k := 51)
    (Rows42.single Row050.closed)
    (Rows42.single Row051.closed))
    (Rows42.merge (k := 53)
    (Rows42.single Row052.closed)
    (Rows42.merge (k := 54)
    (Rows42.single Row053.closed)
    (Rows42.single Row054.closed))))
    (Rows42.merge (k := 57)
    (Rows42.merge (k := 56)
    (Rows42.single Row055.closed)
    (Rows42.single Row056.closed))
    (Rows42.merge (k := 58)
    (Rows42.single Row057.closed)
    (Rows42.merge (k := 59)
    (Rows42.single Row058.closed)
    (Rows42.single Row059.closed)))))

end RankCompetition.NR01.Odd.Ten.Verify
