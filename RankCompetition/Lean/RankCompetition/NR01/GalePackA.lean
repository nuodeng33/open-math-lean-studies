module

public import RankCompetition.NR01.GaleExclude
public import RankCompetition.NR01.GaleRun00
public import RankCompetition.NR01.GaleRun01
public import RankCompetition.NR01.GaleRun02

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

theorem noRun00 : ¬ Occurs (catalogue 0) :=
  excluded (q:=Run00.q) (n:=25) rfl (by decide +kernel) Run00.closed

theorem noRun01 : ¬ Occurs (catalogue 1) :=
  excluded (q:=Run01.q) (n:=26) rfl (by decide +kernel) Run01.closed

theorem noRun02 : ¬ Occurs (catalogue 2) :=
  excluded (q:=Run02.q) (n:=27) rfl (by decide +kernel) Run02.closed

end RankCompetition.NR01.Gale
