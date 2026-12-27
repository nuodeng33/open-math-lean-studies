module

public import RankCompetition.NR01.GaleSweepInterval
public import RankCompetition.NR01.GaleSweepCase120
public import RankCompetition.NR01.GaleSweepCase121
public import RankCompetition.NR01.GaleSweepCase122
public import RankCompetition.NR01.GaleSweepCase123
public import RankCompetition.NR01.GaleSweepCase124
public import RankCompetition.NR01.GaleSweepCase125
public import RankCompetition.NR01.GaleSweepCase126
public import RankCompetition.NR01.GaleSweepCase127
public import RankCompetition.NR01.GaleSweepCase128
public import RankCompetition.NR01.GaleSweepCase129
public import RankCompetition.NR01.GaleSweepCase130
public import RankCompetition.NR01.GaleSweepCase131

/-!
Checked adjacency and terminal obstructions for the half-open roster interval [120, 132).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Sweep

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem closed120 : Excluded 120 121 :=
  single ⟨120,by decide⟩ Raw.Case120.plan Raw.Case120.pivots
    (by decide +kernel) Raw.Case120.closed

theorem closed121 : Excluded 121 122 :=
  single ⟨121,by decide⟩ Raw.Case121.plan Raw.Case121.pivots
    (by decide +kernel) Raw.Case121.closed

theorem closed122 : Excluded 122 123 :=
  single ⟨122,by decide⟩ Raw.Case122.plan Raw.Case122.pivots
    (by decide +kernel) Raw.Case122.closed

theorem closed123 : Excluded 123 124 :=
  single ⟨123,by decide⟩ Raw.Case123.plan Raw.Case123.pivots
    (by decide +kernel) Raw.Case123.closed

theorem closed124 : Excluded 124 125 :=
  single ⟨124,by decide⟩ Raw.Case124.plan Raw.Case124.pivots
    (by decide +kernel) Raw.Case124.closed

theorem closed125 : Excluded 125 126 :=
  single ⟨125,by decide⟩ Raw.Case125.plan Raw.Case125.pivots
    (by decide +kernel) Raw.Case125.closed

theorem closed126 : Excluded 126 127 :=
  single ⟨126,by decide⟩ Raw.Case126.plan Raw.Case126.pivots
    (by decide +kernel) Raw.Case126.closed

theorem closed127 : Excluded 127 128 :=
  single ⟨127,by decide⟩ Raw.Case127.plan Raw.Case127.pivots
    (by decide +kernel) Raw.Case127.closed

theorem closed128 : Excluded 128 129 :=
  single ⟨128,by decide⟩ Raw.Case128.plan Raw.Case128.pivots
    (by decide +kernel) Raw.Case128.closed

theorem closed129 : Excluded 129 130 :=
  single ⟨129,by decide⟩ Raw.Case129.plan Raw.Case129.pivots
    (by decide +kernel) Raw.Case129.closed

theorem closed130 : Excluded 130 131 :=
  single ⟨130,by decide⟩ Raw.Case130.plan Raw.Case130.pivots
    (by decide +kernel) Raw.Case130.closed

theorem closed131 : Excluded 131 132 :=
  single ⟨131,by decide⟩ Raw.Case131.plan Raw.Case131.pivots
    (by decide +kernel) Raw.Case131.closed

theorem interval120 : Excluded 120 132 :=
  (Excluded.join
    (Excluded.join
    (Excluded.join
    (Excluded.join closed120 closed121)
    (Excluded.join closed122 closed123))
    (Excluded.join
    (Excluded.join closed124 closed125)
    (Excluded.join closed126 closed127)))
    (Excluded.join
    (Excluded.join closed128 closed129)
    (Excluded.join closed130 closed131)))

end RankCompetition.NR01.Gale.Sweep
