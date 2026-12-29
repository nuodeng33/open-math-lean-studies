module

public import RankCompetition.NR01.CapOrders
public import RankCompetition.NR01.CapWideCase030
public import RankCompetition.NR01.CapWideCase031
public import RankCompetition.NR01.CapWideCase032
public import RankCompetition.NR01.CapWideCase033
public import RankCompetition.NR01.CapWideCase034
public import RankCompetition.NR01.CapWideCase035
public import RankCompetition.NR01.CapWideCase036
public import RankCompetition.NR01.CapWideCase037
public import RankCompetition.NR01.CapWideCase038
public import RankCompetition.NR01.CapWideCase039

/-!
Certified two-coordinate exclusions for rows 30 through 39.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

theorem band030 : Rows42 30 40 :=
  (Rows42.merge (k := 35)
    (Rows42.merge (k := 32)
    (Rows42.merge (k := 31)
    (Rows42.single Row030.closed)
    (Rows42.single Row031.closed))
    (Rows42.merge (k := 33)
    (Rows42.single Row032.closed)
    (Rows42.merge (k := 34)
    (Rows42.single Row033.closed)
    (Rows42.single Row034.closed))))
    (Rows42.merge (k := 37)
    (Rows42.merge (k := 36)
    (Rows42.single Row035.closed)
    (Rows42.single Row036.closed))
    (Rows42.merge (k := 38)
    (Rows42.single Row037.closed)
    (Rows42.merge (k := 39)
    (Rows42.single Row038.closed)
    (Rows42.single Row039.closed)))))

end RankCompetition.NR01.Odd.Ten.Verify
