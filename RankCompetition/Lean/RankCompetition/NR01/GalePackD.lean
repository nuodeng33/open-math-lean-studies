module

public import RankCompetition.NR01.GaleExclude
public import RankCompetition.NR01.GaleRun17
public import RankCompetition.NR01.GaleRun18
public import RankCompetition.NR01.GaleRun19
public import RankCompetition.NR01.GaleRun20
public import RankCompetition.NR01.GaleRun21
public import RankCompetition.NR01.GaleRun22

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

theorem noRun17 : ¬ Occurs (catalogue 17) :=
  excluded (q:=Run17.q) (n:=26) rfl (by decide +kernel) Run17.closed

theorem noRun18 : ¬ Occurs (catalogue 18) :=
  excluded (q:=Run18.q) (n:=25) rfl (by decide +kernel) Run18.closed

theorem noRun19 : ¬ Occurs (catalogue 19) :=
  excluded (q:=Run19.q) (n:=28) rfl (by decide +kernel) Run19.closed

theorem noRun20 : ¬ Occurs (catalogue 20) :=
  excluded (q:=Run20.q) (n:=26) rfl (by decide +kernel) Run20.closed

theorem noRun21 : ¬ Occurs (catalogue 21) :=
  excluded (q:=Run21.q) (n:=25) rfl (by decide +kernel) Run21.closed

theorem noRun22 : ¬ Occurs (catalogue 22) :=
  excluded (q:=Run22.q) (n:=25) rfl (by decide +kernel) Run22.closed

end RankCompetition.NR01.Gale
