module

public import RankCompetition.NR01.GaleSweepInterval
public import RankCompetition.NR01.GaleSweepCase192
public import RankCompetition.NR01.GaleSweepCase193
public import RankCompetition.NR01.GaleSweepCase194
public import RankCompetition.NR01.GaleSweepCase195
public import RankCompetition.NR01.GaleSweepCase196
public import RankCompetition.NR01.GaleSweepCase197
public import RankCompetition.NR01.GaleSweepCase198
public import RankCompetition.NR01.GaleSweepCase199
public import RankCompetition.NR01.GaleSweepCase200
public import RankCompetition.NR01.GaleSweepCase201
public import RankCompetition.NR01.GaleSweepCase202
public import RankCompetition.NR01.GaleSweepCase203

/-!
Checked adjacency and terminal obstructions for the half-open roster interval [192, 204).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Sweep

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem closed192 : Excluded 192 193 :=
  single ⟨192,by decide⟩ Raw.Case192.plan Raw.Case192.pivots
    (by decide +kernel) Raw.Case192.closed

theorem closed193 : Excluded 193 194 :=
  single ⟨193,by decide⟩ Raw.Case193.plan Raw.Case193.pivots
    (by decide +kernel) Raw.Case193.closed

theorem closed194 : Excluded 194 195 :=
  single ⟨194,by decide⟩ Raw.Case194.plan Raw.Case194.pivots
    (by decide +kernel) Raw.Case194.closed

theorem closed195 : Excluded 195 196 :=
  single ⟨195,by decide⟩ Raw.Case195.plan Raw.Case195.pivots
    (by decide +kernel) Raw.Case195.closed

theorem closed196 : Excluded 196 197 :=
  single ⟨196,by decide⟩ Raw.Case196.plan Raw.Case196.pivots
    (by decide +kernel) Raw.Case196.closed

theorem closed197 : Excluded 197 198 :=
  single ⟨197,by decide⟩ Raw.Case197.plan Raw.Case197.pivots
    (by decide +kernel) Raw.Case197.closed

theorem closed198 : Excluded 198 199 :=
  single ⟨198,by decide⟩ Raw.Case198.plan Raw.Case198.pivots
    (by decide +kernel) Raw.Case198.closed

theorem closed199 : Excluded 199 200 :=
  single ⟨199,by decide⟩ Raw.Case199.plan Raw.Case199.pivots
    (by decide +kernel) Raw.Case199.closed

theorem closed200 : Excluded 200 201 :=
  single ⟨200,by decide⟩ Raw.Case200.plan Raw.Case200.pivots
    (by decide +kernel) Raw.Case200.closed

theorem closed201 : Excluded 201 202 :=
  single ⟨201,by decide⟩ Raw.Case201.plan Raw.Case201.pivots
    (by decide +kernel) Raw.Case201.closed

theorem closed202 : Excluded 202 203 :=
  single ⟨202,by decide⟩ Raw.Case202.plan Raw.Case202.pivots
    (by decide +kernel) Raw.Case202.closed

theorem closed203 : Excluded 203 204 :=
  single ⟨203,by decide⟩ Raw.Case203.plan Raw.Case203.pivots
    (by decide +kernel) Raw.Case203.closed

theorem interval192 : Excluded 192 204 :=
  (Excluded.join
    (Excluded.join
    (Excluded.join
    (Excluded.join closed192 closed193)
    (Excluded.join closed194 closed195))
    (Excluded.join
    (Excluded.join closed196 closed197)
    (Excluded.join closed198 closed199)))
    (Excluded.join
    (Excluded.join closed200 closed201)
    (Excluded.join closed202 closed203)))

end RankCompetition.NR01.Gale.Sweep
