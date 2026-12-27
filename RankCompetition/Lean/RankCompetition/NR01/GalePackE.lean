module

public import RankCompetition.NR01.GaleExclude
public import RankCompetition.NR01.GaleRun23
public import RankCompetition.NR01.GaleRun24
public import RankCompetition.NR01.GaleRun25
public import RankCompetition.NR01.GaleRun26
public import RankCompetition.NR01.GaleRun27
public import RankCompetition.NR01.GaleRun28

/-!
Each roster is excluded by verifying its support and cut columns, then using the checked finite search.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

theorem noRun23 : ¬ Occurs (catalogue 23) :=
  excluded (q:=Run23.q) (n:=29) rfl (by decide +kernel) Run23.closed

theorem noRun24 : ¬ Occurs (catalogue 24) :=
  excluded (q:=Run24.q) (n:=26) rfl (by decide +kernel) Run24.closed

theorem noRun25 : ¬ Occurs (catalogue 25) :=
  excluded (q:=Run25.q) (n:=26) rfl (by decide +kernel) Run25.closed

theorem noRun26 : ¬ Occurs (catalogue 26) :=
  excluded (q:=Run26.q) (n:=26) rfl (by decide +kernel) Run26.closed

theorem noRun27 : ¬ Occurs (catalogue 27) :=
  excluded (q:=Run27.q) (n:=27) rfl (by decide +kernel) Run27.closed

theorem noRun28 : ¬ Occurs (catalogue 28) :=
  excluded (q:=Run28.q) (n:=25) rfl (by decide +kernel) Run28.closed

end RankCompetition.NR01.Gale
