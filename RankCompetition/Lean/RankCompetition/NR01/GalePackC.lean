module

public import RankCompetition.NR01.GaleExclude
public import RankCompetition.NR01.GaleRun10
public import RankCompetition.NR01.GaleRun11
public import RankCompetition.NR01.GaleRun12
public import RankCompetition.NR01.GaleRun13
public import RankCompetition.NR01.GaleRun14
public import RankCompetition.NR01.GaleRun15
public import RankCompetition.NR01.GaleRun16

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

theorem noRun10 : ¬ Occurs (catalogue 10) :=
  excluded (q:=Run10.q) (n:=27) rfl (by decide +kernel) Run10.closed

theorem noRun11 : ¬ Occurs (catalogue 11) :=
  excluded (q:=Run11.q) (n:=25) rfl (by decide +kernel) Run11.closed

theorem noRun12 : ¬ Occurs (catalogue 12) :=
  excluded (q:=Run12.q) (n:=27) rfl (by decide +kernel) Run12.closed

theorem noRun13 : ¬ Occurs (catalogue 13) :=
  excluded (q:=Run13.q) (n:=25) rfl (by decide +kernel) Run13.closed

theorem noRun14 : ¬ Occurs (catalogue 14) :=
  excluded (q:=Run14.q) (n:=25) rfl (by decide +kernel) Run14.closed

theorem noRun15 : ¬ Occurs (catalogue 15) :=
  excluded (q:=Run15.q) (n:=28) rfl (by decide +kernel) Run15.closed

theorem noRun16 : ¬ Occurs (catalogue 16) :=
  excluded (q:=Run16.q) (n:=25) rfl (by decide +kernel) Run16.closed

end RankCompetition.NR01.Gale
