module

public import RankCompetition.NR01.CapOrders
public import RankCompetition.NR01.CapWideCase060
public import RankCompetition.NR01.CapWideCase061
public import RankCompetition.NR01.CapWideCase062
public import RankCompetition.NR01.CapWideCase063
public import RankCompetition.NR01.CapWideCase064
public import RankCompetition.NR01.CapWideCase065
public import RankCompetition.NR01.CapWideCase066
public import RankCompetition.NR01.CapWideCase067
public import RankCompetition.NR01.CapWideCase068
public import RankCompetition.NR01.CapWideCase069

/-!
Certified two-coordinate exclusions for rows 60 through 69.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

theorem band060 : Rows42 60 70 :=
  (Rows42.merge (k := 65)
    (Rows42.merge (k := 62)
    (Rows42.merge (k := 61)
    (Rows42.single Row060.closed)
    (Rows42.single Row061.closed))
    (Rows42.merge (k := 63)
    (Rows42.single Row062.closed)
    (Rows42.merge (k := 64)
    (Rows42.single Row063.closed)
    (Rows42.single Row064.closed))))
    (Rows42.merge (k := 67)
    (Rows42.merge (k := 66)
    (Rows42.single Row065.closed)
    (Rows42.single Row066.closed))
    (Rows42.merge (k := 68)
    (Rows42.single Row067.closed)
    (Rows42.merge (k := 69)
    (Rows42.single Row068.closed)
    (Rows42.single Row069.closed)))))

end RankCompetition.NR01.Odd.Ten.Verify
