module

public import RankCompetition.NR01.CapOrders
public import RankCompetition.NR01.CapWideCase130
public import RankCompetition.NR01.CapWideCase131
public import RankCompetition.NR01.CapWideCase132
public import RankCompetition.NR01.CapWideCase133
public import RankCompetition.NR01.CapWideCase134
public import RankCompetition.NR01.CapWideCase135
public import RankCompetition.NR01.CapWideCase136
public import RankCompetition.NR01.CapWideCase137
public import RankCompetition.NR01.CapWideCase138

/-!
Certified two-coordinate exclusions for rows 130 through 138.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

theorem band130 : Rows42 130 139 :=
  (Rows42.merge (k := 134)
    (Rows42.merge (k := 132)
    (Rows42.merge (k := 131)
    (Rows42.single Row130.closed)
    (Rows42.single Row131.closed))
    (Rows42.merge (k := 133)
    (Rows42.single Row132.closed)
    (Rows42.single Row133.closed)))
    (Rows42.merge (k := 136)
    (Rows42.merge (k := 135)
    (Rows42.single Row134.closed)
    (Rows42.single Row135.closed))
    (Rows42.merge (k := 137)
    (Rows42.single Row136.closed)
    (Rows42.merge (k := 138)
    (Rows42.single Row137.closed)
    (Rows42.single Row138.closed)))))

end RankCompetition.NR01.Odd.Ten.Verify
