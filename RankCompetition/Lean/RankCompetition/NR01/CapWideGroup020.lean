module

public import RankCompetition.NR01.CapOrders
public import RankCompetition.NR01.CapWideCase020
public import RankCompetition.NR01.CapWideCase021
public import RankCompetition.NR01.CapWideCase022
public import RankCompetition.NR01.CapWideCase023
public import RankCompetition.NR01.CapWideCase024
public import RankCompetition.NR01.CapWideCase025
public import RankCompetition.NR01.CapWideCase026
public import RankCompetition.NR01.CapWideCase027
public import RankCompetition.NR01.CapWideCase028
public import RankCompetition.NR01.CapWideCase029

/-!
Certified two-coordinate exclusions for rows 20 through 29.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

theorem band020 : Rows42 20 30 :=
  (Rows42.merge (k := 25)
    (Rows42.merge (k := 22)
    (Rows42.merge (k := 21)
    (Rows42.single Row020.closed)
    (Rows42.single Row021.closed))
    (Rows42.merge (k := 23)
    (Rows42.single Row022.closed)
    (Rows42.merge (k := 24)
    (Rows42.single Row023.closed)
    (Rows42.single Row024.closed))))
    (Rows42.merge (k := 27)
    (Rows42.merge (k := 26)
    (Rows42.single Row025.closed)
    (Rows42.single Row026.closed))
    (Rows42.merge (k := 28)
    (Rows42.single Row027.closed)
    (Rows42.merge (k := 29)
    (Rows42.single Row028.closed)
    (Rows42.single Row029.closed)))))

end RankCompetition.NR01.Odd.Ten.Verify
