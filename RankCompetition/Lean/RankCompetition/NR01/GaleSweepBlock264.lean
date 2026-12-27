module

public import RankCompetition.NR01.GaleSweepInterval
public import RankCompetition.NR01.GaleSweepCase264
public import RankCompetition.NR01.GaleSweepCase265
public import RankCompetition.NR01.GaleSweepCase266
public import RankCompetition.NR01.GaleSweepCase267
public import RankCompetition.NR01.GaleSweepCase268
public import RankCompetition.NR01.GaleSweepCase269
public import RankCompetition.NR01.GaleSweepCase270
public import RankCompetition.NR01.GaleSweepCase271
public import RankCompetition.NR01.GaleSweepCase272
public import RankCompetition.NR01.GaleSweepCase273
public import RankCompetition.NR01.GaleSweepCase274
public import RankCompetition.NR01.GaleSweepCase275

/-!
Checked adjacency and terminal obstructions for the half-open roster interval [264, 276).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Sweep

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem closed264 : Excluded 264 265 :=
  single ⟨264,by decide⟩ Raw.Case264.plan Raw.Case264.pivots
    (by decide +kernel) Raw.Case264.closed

theorem closed265 : Excluded 265 266 :=
  single ⟨265,by decide⟩ Raw.Case265.plan Raw.Case265.pivots
    (by decide +kernel) Raw.Case265.closed

theorem closed266 : Excluded 266 267 :=
  single ⟨266,by decide⟩ Raw.Case266.plan Raw.Case266.pivots
    (by decide +kernel) Raw.Case266.closed

theorem closed267 : Excluded 267 268 :=
  single ⟨267,by decide⟩ Raw.Case267.plan Raw.Case267.pivots
    (by decide +kernel) Raw.Case267.closed

theorem closed268 : Excluded 268 269 :=
  single ⟨268,by decide⟩ Raw.Case268.plan Raw.Case268.pivots
    (by decide +kernel) Raw.Case268.closed

theorem closed269 : Excluded 269 270 :=
  single ⟨269,by decide⟩ Raw.Case269.plan Raw.Case269.pivots
    (by decide +kernel) Raw.Case269.closed

theorem closed270 : Excluded 270 271 :=
  single ⟨270,by decide⟩ Raw.Case270.plan Raw.Case270.pivots
    (by decide +kernel) Raw.Case270.closed

theorem closed271 : Excluded 271 272 :=
  single ⟨271,by decide⟩ Raw.Case271.plan Raw.Case271.pivots
    (by decide +kernel) Raw.Case271.closed

theorem closed272 : Excluded 272 273 :=
  single ⟨272,by decide⟩ Raw.Case272.plan Raw.Case272.pivots
    (by decide +kernel) Raw.Case272.closed

theorem closed273 : Excluded 273 274 :=
  single ⟨273,by decide⟩ Raw.Case273.plan Raw.Case273.pivots
    (by decide +kernel) Raw.Case273.closed

theorem closed274 : Excluded 274 275 :=
  single ⟨274,by decide⟩ Raw.Case274.plan Raw.Case274.pivots
    (by decide +kernel) Raw.Case274.closed

theorem closed275 : Excluded 275 276 :=
  single ⟨275,by decide⟩ Raw.Case275.plan Raw.Case275.pivots
    (by decide +kernel) Raw.Case275.closed

theorem interval264 : Excluded 264 276 :=
  (Excluded.join
    (Excluded.join
    (Excluded.join
    (Excluded.join closed264 closed265)
    (Excluded.join closed266 closed267))
    (Excluded.join
    (Excluded.join closed268 closed269)
    (Excluded.join closed270 closed271)))
    (Excluded.join
    (Excluded.join closed272 closed273)
    (Excluded.join closed274 closed275)))

end RankCompetition.NR01.Gale.Sweep
