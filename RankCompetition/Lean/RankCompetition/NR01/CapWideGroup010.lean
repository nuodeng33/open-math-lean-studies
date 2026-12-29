module

public import RankCompetition.NR01.CapOrders
public import RankCompetition.NR01.CapWideCase010
public import RankCompetition.NR01.CapWideCase011
public import RankCompetition.NR01.CapWideCase012
public import RankCompetition.NR01.CapWideCase013
public import RankCompetition.NR01.CapWideCase014
public import RankCompetition.NR01.CapWideCase015
public import RankCompetition.NR01.CapWideCase016
public import RankCompetition.NR01.CapWideCase017
public import RankCompetition.NR01.CapWideCase018
public import RankCompetition.NR01.CapWideCase019

/-!
Certified two-coordinate exclusions for rows 10 through 19.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

theorem band010 : Rows42 10 20 :=
  (Rows42.merge (k := 15)
    (Rows42.merge (k := 12)
    (Rows42.merge (k := 11)
    (Rows42.single Row010.closed)
    (Rows42.single Row011.closed))
    (Rows42.merge (k := 13)
    (Rows42.single Row012.closed)
    (Rows42.merge (k := 14)
    (Rows42.single Row013.closed)
    (Rows42.single Row014.closed))))
    (Rows42.merge (k := 17)
    (Rows42.merge (k := 16)
    (Rows42.single Row015.closed)
    (Rows42.single Row016.closed))
    (Rows42.merge (k := 18)
    (Rows42.single Row017.closed)
    (Rows42.merge (k := 19)
    (Rows42.single Row018.closed)
    (Rows42.single Row019.closed)))))

end RankCompetition.NR01.Odd.Ten.Verify
