module

public import RankCompetition.NR01.CapOrders
public import RankCompetition.NR01.CapWideCase100
public import RankCompetition.NR01.CapWideCase101
public import RankCompetition.NR01.CapWideCase102
public import RankCompetition.NR01.CapWideCase103
public import RankCompetition.NR01.CapWideCase104
public import RankCompetition.NR01.CapWideCase105
public import RankCompetition.NR01.CapWideCase106
public import RankCompetition.NR01.CapWideCase107
public import RankCompetition.NR01.CapWideCase108
public import RankCompetition.NR01.CapWideCase109

/-!
Certified two-coordinate exclusions for rows 100 through 109.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

theorem band100 : Rows42 100 110 :=
  (Rows42.merge (k := 105)
    (Rows42.merge (k := 102)
    (Rows42.merge (k := 101)
    (Rows42.single Row100.closed)
    (Rows42.single Row101.closed))
    (Rows42.merge (k := 103)
    (Rows42.single Row102.closed)
    (Rows42.merge (k := 104)
    (Rows42.single Row103.closed)
    (Rows42.single Row104.closed))))
    (Rows42.merge (k := 107)
    (Rows42.merge (k := 106)
    (Rows42.single Row105.closed)
    (Rows42.single Row106.closed))
    (Rows42.merge (k := 108)
    (Rows42.single Row107.closed)
    (Rows42.merge (k := 109)
    (Rows42.single Row108.closed)
    (Rows42.single Row109.closed)))))

end RankCompetition.NR01.Odd.Ten.Verify
