module

public import RankCompetition.NR01.CapWideGroup000
public import RankCompetition.NR01.CapWideGroup010
public import RankCompetition.NR01.CapWideGroup020
public import RankCompetition.NR01.CapWideGroup030
public import RankCompetition.NR01.CapWideGroup040
public import RankCompetition.NR01.CapWideGroup050
public import RankCompetition.NR01.CapWideGroup060
public import RankCompetition.NR01.CapWideGroup070
public import RankCompetition.NR01.CapWideGroup080
public import RankCompetition.NR01.CapWideGroup090
public import RankCompetition.NR01.CapWideGroup100
public import RankCompetition.NR01.CapWideGroup110
public import RankCompetition.NR01.CapWideGroup120
public import RankCompetition.NR01.CapWideGroup130

/-!
Exclusion with two hidden vertices for every row of the 42-vertex tables.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

theorem covered42 : Rows42 0 139 :=
  (Rows42.merge (k := 70)
    (Rows42.merge (k := 30)
    (Rows42.merge (k := 10)
    band000
    (Rows42.merge (k := 20)
    band010
    band020))
    (Rows42.merge (k := 50)
    (Rows42.merge (k := 40)
    band030
    band040)
    (Rows42.merge (k := 60)
    band050
    band060)))
    (Rows42.merge (k := 100)
    (Rows42.merge (k := 80)
    band070
    (Rows42.merge (k := 90)
    band080
    band090))
    (Rows42.merge (k := 120)
    (Rows42.merge (k := 110)
    band100
    band110)
    (Rows42.merge (k := 130)
    band120
    band130))))

end RankCompetition.NR01.Odd.Ten.Verify
