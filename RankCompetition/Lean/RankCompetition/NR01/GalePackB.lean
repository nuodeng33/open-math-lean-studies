module

public import RankCompetition.NR01.GaleExclude
public import RankCompetition.NR01.GaleRun03
public import RankCompetition.NR01.GaleRun04
public import RankCompetition.NR01.GaleRun05
public import RankCompetition.NR01.GaleRun06
public import RankCompetition.NR01.GaleRun07
public import RankCompetition.NR01.GaleRun08
public import RankCompetition.NR01.GaleRun09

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

theorem noRun03 : ¬ Occurs (catalogue 3) :=
  excluded (q:=Run03.q) (n:=25) rfl (by decide +kernel) Run03.closed

theorem noRun04 : ¬ Occurs (catalogue 4) :=
  excluded (q:=Run04.q) (n:=25) rfl (by decide +kernel) Run04.closed

theorem noRun05 : ¬ Occurs (catalogue 5) :=
  excluded (q:=Run05.q) (n:=25) rfl (by decide +kernel) Run05.closed

theorem noRun06 : ¬ Occurs (catalogue 6) :=
  excluded (q:=Run06.q) (n:=28) rfl (by decide +kernel) Run06.closed

theorem noRun07 : ¬ Occurs (catalogue 7) :=
  excluded (q:=Run07.q) (n:=25) rfl (by decide +kernel) Run07.closed

theorem noRun08 : ¬ Occurs (catalogue 8) :=
  excluded (q:=Run08.q) (n:=25) rfl (by decide +kernel) Run08.closed

theorem noRun09 : ¬ Occurs (catalogue 9) :=
  excluded (q:=Run09.q) (n:=26) rfl (by decide +kernel) Run09.closed

end RankCompetition.NR01.Gale
