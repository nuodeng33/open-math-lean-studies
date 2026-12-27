module

public import RankCompetition.NR01.GaleExclude
public import RankCompetition.NR01.GaleRun29
public import RankCompetition.NR01.GaleRun30
public import RankCompetition.NR01.GaleRun31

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

theorem noRun29 : ¬ Occurs (catalogue 29) :=
  excluded (q:=Run29.q) (n:=30) rfl (by decide +kernel) Run29.closed

theorem noRun30 : ¬ Occurs (catalogue 30) :=
  excluded (q:=Run30.q) (n:=27) rfl (by decide +kernel) Run30.closed

theorem noRun31 : ¬ Occurs (catalogue 31) :=
  excluded (q:=Run31.q) (n:=25) rfl (by decide +kernel) Run31.closed

end RankCompetition.NR01.Gale
