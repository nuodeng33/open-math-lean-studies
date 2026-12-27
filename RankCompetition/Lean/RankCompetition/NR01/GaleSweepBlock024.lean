module

public import RankCompetition.NR01.GaleSweepInterval
public import RankCompetition.NR01.GaleSweepCase024
public import RankCompetition.NR01.GaleSweepCase025
public import RankCompetition.NR01.GaleSweepCase026
public import RankCompetition.NR01.GaleSweepCase027
public import RankCompetition.NR01.GaleSweepCase028
public import RankCompetition.NR01.GaleSweepCase029
public import RankCompetition.NR01.GaleSweepCase030
public import RankCompetition.NR01.GaleSweepCase031
public import RankCompetition.NR01.GaleSweepCase032
public import RankCompetition.NR01.GaleSweepCase033
public import RankCompetition.NR01.GaleSweepCase034
public import RankCompetition.NR01.GaleSweepCase035

/-!
Checked adjacency and terminal obstructions for the half-open roster interval [24, 36).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Sweep

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem closed024 : Excluded 24 25 :=
  single ⟨24,by decide⟩ Raw.Case024.plan Raw.Case024.pivots
    (by decide +kernel) Raw.Case024.closed

theorem closed025 : Excluded 25 26 :=
  single ⟨25,by decide⟩ Raw.Case025.plan Raw.Case025.pivots
    (by decide +kernel) Raw.Case025.closed

theorem closed026 : Excluded 26 27 :=
  single ⟨26,by decide⟩ Raw.Case026.plan Raw.Case026.pivots
    (by decide +kernel) Raw.Case026.closed

theorem closed027 : Excluded 27 28 :=
  single ⟨27,by decide⟩ Raw.Case027.plan Raw.Case027.pivots
    (by decide +kernel) Raw.Case027.closed

theorem closed028 : Excluded 28 29 :=
  single ⟨28,by decide⟩ Raw.Case028.plan Raw.Case028.pivots
    (by decide +kernel) Raw.Case028.closed

theorem closed029 : Excluded 29 30 :=
  single ⟨29,by decide⟩ Raw.Case029.plan Raw.Case029.pivots
    (by decide +kernel) Raw.Case029.closed

theorem closed030 : Excluded 30 31 :=
  single ⟨30,by decide⟩ Raw.Case030.plan Raw.Case030.pivots
    (by decide +kernel) Raw.Case030.closed

theorem closed031 : Excluded 31 32 :=
  single ⟨31,by decide⟩ Raw.Case031.plan Raw.Case031.pivots
    (by decide +kernel) Raw.Case031.closed

theorem closed032 : Excluded 32 33 :=
  single ⟨32,by decide⟩ Raw.Case032.plan Raw.Case032.pivots
    (by decide +kernel) Raw.Case032.closed

theorem closed033 : Excluded 33 34 :=
  single ⟨33,by decide⟩ Raw.Case033.plan Raw.Case033.pivots
    (by decide +kernel) Raw.Case033.closed

theorem closed034 : Excluded 34 35 :=
  single ⟨34,by decide⟩ Raw.Case034.plan Raw.Case034.pivots
    (by decide +kernel) Raw.Case034.closed

theorem closed035 : Excluded 35 36 :=
  single ⟨35,by decide⟩ Raw.Case035.plan Raw.Case035.pivots
    (by decide +kernel) Raw.Case035.closed

theorem interval024 : Excluded 24 36 :=
  (Excluded.join
    (Excluded.join
    (Excluded.join
    (Excluded.join closed024 closed025)
    (Excluded.join closed026 closed027))
    (Excluded.join
    (Excluded.join closed028 closed029)
    (Excluded.join closed030 closed031)))
    (Excluded.join
    (Excluded.join closed032 closed033)
    (Excluded.join closed034 closed035)))

end RankCompetition.NR01.Gale.Sweep
