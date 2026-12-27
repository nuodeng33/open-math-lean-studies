module

public import RankCompetition.NR01.GaleSweepInterval
public import RankCompetition.NR01.GaleSweepCase072
public import RankCompetition.NR01.GaleSweepCase073
public import RankCompetition.NR01.GaleSweepCase074
public import RankCompetition.NR01.GaleSweepCase075
public import RankCompetition.NR01.GaleSweepCase076
public import RankCompetition.NR01.GaleSweepCase077
public import RankCompetition.NR01.GaleSweepCase078
public import RankCompetition.NR01.GaleSweepCase079
public import RankCompetition.NR01.GaleSweepCase080
public import RankCompetition.NR01.GaleSweepCase081
public import RankCompetition.NR01.GaleSweepCase082
public import RankCompetition.NR01.GaleSweepCase083

/-!
Checked adjacency and terminal obstructions for the half-open roster interval [72, 84).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Sweep

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem closed072 : Excluded 72 73 :=
  single ⟨72,by decide⟩ Raw.Case072.plan Raw.Case072.pivots
    (by decide +kernel) Raw.Case072.closed

theorem closed073 : Excluded 73 74 :=
  single ⟨73,by decide⟩ Raw.Case073.plan Raw.Case073.pivots
    (by decide +kernel) Raw.Case073.closed

theorem closed074 : Excluded 74 75 :=
  single ⟨74,by decide⟩ Raw.Case074.plan Raw.Case074.pivots
    (by decide +kernel) Raw.Case074.closed

theorem closed075 : Excluded 75 76 :=
  single ⟨75,by decide⟩ Raw.Case075.plan Raw.Case075.pivots
    (by decide +kernel) Raw.Case075.closed

theorem closed076 : Excluded 76 77 :=
  single ⟨76,by decide⟩ Raw.Case076.plan Raw.Case076.pivots
    (by decide +kernel) Raw.Case076.closed

theorem closed077 : Excluded 77 78 :=
  single ⟨77,by decide⟩ Raw.Case077.plan Raw.Case077.pivots
    (by decide +kernel) Raw.Case077.closed

theorem closed078 : Excluded 78 79 :=
  single ⟨78,by decide⟩ Raw.Case078.plan Raw.Case078.pivots
    (by decide +kernel) Raw.Case078.closed

theorem closed079 : Excluded 79 80 :=
  single ⟨79,by decide⟩ Raw.Case079.plan Raw.Case079.pivots
    (by decide +kernel) Raw.Case079.closed

theorem closed080 : Excluded 80 81 :=
  single ⟨80,by decide⟩ Raw.Case080.plan Raw.Case080.pivots
    (by decide +kernel) Raw.Case080.closed

theorem closed081 : Excluded 81 82 :=
  single ⟨81,by decide⟩ Raw.Case081.plan Raw.Case081.pivots
    (by decide +kernel) Raw.Case081.closed

theorem closed082 : Excluded 82 83 :=
  single ⟨82,by decide⟩ Raw.Case082.plan Raw.Case082.pivots
    (by decide +kernel) Raw.Case082.closed

theorem closed083 : Excluded 83 84 :=
  single ⟨83,by decide⟩ Raw.Case083.plan Raw.Case083.pivots
    (by decide +kernel) Raw.Case083.closed

theorem interval072 : Excluded 72 84 :=
  (Excluded.join
    (Excluded.join
    (Excluded.join
    (Excluded.join closed072 closed073)
    (Excluded.join closed074 closed075))
    (Excluded.join
    (Excluded.join closed076 closed077)
    (Excluded.join closed078 closed079)))
    (Excluded.join
    (Excluded.join closed080 closed081)
    (Excluded.join closed082 closed083)))

end RankCompetition.NR01.Gale.Sweep
