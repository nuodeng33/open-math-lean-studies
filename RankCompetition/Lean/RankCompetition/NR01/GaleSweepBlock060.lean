module

public import RankCompetition.NR01.GaleSweepInterval
public import RankCompetition.NR01.GaleSweepCase060
public import RankCompetition.NR01.GaleSweepCase061
public import RankCompetition.NR01.GaleSweepCase062
public import RankCompetition.NR01.GaleSweepCase063
public import RankCompetition.NR01.GaleSweepCase064
public import RankCompetition.NR01.GaleSweepCase065
public import RankCompetition.NR01.GaleSweepCase066
public import RankCompetition.NR01.GaleSweepCase067
public import RankCompetition.NR01.GaleSweepCase068
public import RankCompetition.NR01.GaleSweepCase069
public import RankCompetition.NR01.GaleSweepCase070
public import RankCompetition.NR01.GaleSweepCase071

/-!
Checked adjacency and terminal obstructions for the half-open roster interval [60, 72).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Sweep

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem closed060 : Excluded 60 61 :=
  single ⟨60,by decide⟩ Raw.Case060.plan Raw.Case060.pivots
    (by decide +kernel) Raw.Case060.closed

theorem closed061 : Excluded 61 62 :=
  single ⟨61,by decide⟩ Raw.Case061.plan Raw.Case061.pivots
    (by decide +kernel) Raw.Case061.closed

theorem closed062 : Excluded 62 63 :=
  single ⟨62,by decide⟩ Raw.Case062.plan Raw.Case062.pivots
    (by decide +kernel) Raw.Case062.closed

theorem closed063 : Excluded 63 64 :=
  single ⟨63,by decide⟩ Raw.Case063.plan Raw.Case063.pivots
    (by decide +kernel) Raw.Case063.closed

theorem closed064 : Excluded 64 65 :=
  single ⟨64,by decide⟩ Raw.Case064.plan Raw.Case064.pivots
    (by decide +kernel) Raw.Case064.closed

theorem closed065 : Excluded 65 66 :=
  single ⟨65,by decide⟩ Raw.Case065.plan Raw.Case065.pivots
    (by decide +kernel) Raw.Case065.closed

theorem closed066 : Excluded 66 67 :=
  single ⟨66,by decide⟩ Raw.Case066.plan Raw.Case066.pivots
    (by decide +kernel) Raw.Case066.closed

theorem closed067 : Excluded 67 68 :=
  single ⟨67,by decide⟩ Raw.Case067.plan Raw.Case067.pivots
    (by decide +kernel) Raw.Case067.closed

theorem closed068 : Excluded 68 69 :=
  single ⟨68,by decide⟩ Raw.Case068.plan Raw.Case068.pivots
    (by decide +kernel) Raw.Case068.closed

theorem closed069 : Excluded 69 70 :=
  single ⟨69,by decide⟩ Raw.Case069.plan Raw.Case069.pivots
    (by decide +kernel) Raw.Case069.closed

theorem closed070 : Excluded 70 71 :=
  single ⟨70,by decide⟩ Raw.Case070.plan Raw.Case070.pivots
    (by decide +kernel) Raw.Case070.closed

theorem closed071 : Excluded 71 72 :=
  single ⟨71,by decide⟩ Raw.Case071.plan Raw.Case071.pivots
    (by decide +kernel) Raw.Case071.closed

theorem interval060 : Excluded 60 72 :=
  (Excluded.join
    (Excluded.join
    (Excluded.join
    (Excluded.join closed060 closed061)
    (Excluded.join closed062 closed063))
    (Excluded.join
    (Excluded.join closed064 closed065)
    (Excluded.join closed066 closed067)))
    (Excluded.join
    (Excluded.join closed068 closed069)
    (Excluded.join closed070 closed071)))

end RankCompetition.NR01.Gale.Sweep
