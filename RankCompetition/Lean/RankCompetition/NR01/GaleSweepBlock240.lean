module

public import RankCompetition.NR01.GaleSweepInterval
public import RankCompetition.NR01.GaleSweepCase240
public import RankCompetition.NR01.GaleSweepCase241
public import RankCompetition.NR01.GaleSweepCase242
public import RankCompetition.NR01.GaleSweepCase243
public import RankCompetition.NR01.GaleSweepCase244
public import RankCompetition.NR01.GaleSweepCase245
public import RankCompetition.NR01.GaleSweepCase246
public import RankCompetition.NR01.GaleSweepCase247
public import RankCompetition.NR01.GaleSweepCase248
public import RankCompetition.NR01.GaleSweepCase249
public import RankCompetition.NR01.GaleSweepCase250
public import RankCompetition.NR01.GaleSweepCase251

/-!
Checked adjacency and terminal obstructions for the half-open roster interval [240, 252).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Sweep

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem closed240 : Excluded 240 241 :=
  single ⟨240,by decide⟩ Raw.Case240.plan Raw.Case240.pivots
    (by decide +kernel) Raw.Case240.closed

theorem closed241 : Excluded 241 242 :=
  single ⟨241,by decide⟩ Raw.Case241.plan Raw.Case241.pivots
    (by decide +kernel) Raw.Case241.closed

theorem closed242 : Excluded 242 243 :=
  single ⟨242,by decide⟩ Raw.Case242.plan Raw.Case242.pivots
    (by decide +kernel) Raw.Case242.closed

theorem closed243 : Excluded 243 244 :=
  single ⟨243,by decide⟩ Raw.Case243.plan Raw.Case243.pivots
    (by decide +kernel) Raw.Case243.closed

theorem closed244 : Excluded 244 245 :=
  single ⟨244,by decide⟩ Raw.Case244.plan Raw.Case244.pivots
    (by decide +kernel) Raw.Case244.closed

theorem closed245 : Excluded 245 246 :=
  single ⟨245,by decide⟩ Raw.Case245.plan Raw.Case245.pivots
    (by decide +kernel) Raw.Case245.closed

theorem closed246 : Excluded 246 247 :=
  single ⟨246,by decide⟩ Raw.Case246.plan Raw.Case246.pivots
    (by decide +kernel) Raw.Case246.closed

theorem closed247 : Excluded 247 248 :=
  single ⟨247,by decide⟩ Raw.Case247.plan Raw.Case247.pivots
    (by decide +kernel) Raw.Case247.closed

theorem closed248 : Excluded 248 249 :=
  single ⟨248,by decide⟩ Raw.Case248.plan Raw.Case248.pivots
    (by decide +kernel) Raw.Case248.closed

theorem closed249 : Excluded 249 250 :=
  single ⟨249,by decide⟩ Raw.Case249.plan Raw.Case249.pivots
    (by decide +kernel) Raw.Case249.closed

theorem closed250 : Excluded 250 251 :=
  single ⟨250,by decide⟩ Raw.Case250.plan Raw.Case250.pivots
    (by decide +kernel) Raw.Case250.closed

theorem closed251 : Excluded 251 252 :=
  single ⟨251,by decide⟩ Raw.Case251.plan Raw.Case251.pivots
    (by decide +kernel) Raw.Case251.closed

theorem interval240 : Excluded 240 252 :=
  (Excluded.join
    (Excluded.join
    (Excluded.join
    (Excluded.join closed240 closed241)
    (Excluded.join closed242 closed243))
    (Excluded.join
    (Excluded.join closed244 closed245)
    (Excluded.join closed246 closed247)))
    (Excluded.join
    (Excluded.join closed248 closed249)
    (Excluded.join closed250 closed251)))

end RankCompetition.NR01.Gale.Sweep
