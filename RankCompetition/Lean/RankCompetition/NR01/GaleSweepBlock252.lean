module

public import RankCompetition.NR01.GaleSweepInterval
public import RankCompetition.NR01.GaleSweepCase252
public import RankCompetition.NR01.GaleSweepCase253
public import RankCompetition.NR01.GaleSweepCase254
public import RankCompetition.NR01.GaleSweepCase255
public import RankCompetition.NR01.GaleSweepCase256
public import RankCompetition.NR01.GaleSweepCase257
public import RankCompetition.NR01.GaleSweepCase258
public import RankCompetition.NR01.GaleSweepCase259
public import RankCompetition.NR01.GaleSweepCase260
public import RankCompetition.NR01.GaleSweepCase261
public import RankCompetition.NR01.GaleSweepCase262
public import RankCompetition.NR01.GaleSweepCase263

/-!
Checked adjacency and terminal obstructions for the half-open roster interval [252, 264).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Sweep

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem closed252 : Excluded 252 253 :=
  single ⟨252,by decide⟩ Raw.Case252.plan Raw.Case252.pivots
    (by decide +kernel) Raw.Case252.closed

theorem closed253 : Excluded 253 254 :=
  single ⟨253,by decide⟩ Raw.Case253.plan Raw.Case253.pivots
    (by decide +kernel) Raw.Case253.closed

theorem closed254 : Excluded 254 255 :=
  single ⟨254,by decide⟩ Raw.Case254.plan Raw.Case254.pivots
    (by decide +kernel) Raw.Case254.closed

theorem closed255 : Excluded 255 256 :=
  single ⟨255,by decide⟩ Raw.Case255.plan Raw.Case255.pivots
    (by decide +kernel) Raw.Case255.closed

theorem closed256 : Excluded 256 257 :=
  single ⟨256,by decide⟩ Raw.Case256.plan Raw.Case256.pivots
    (by decide +kernel) Raw.Case256.closed

theorem closed257 : Excluded 257 258 :=
  single ⟨257,by decide⟩ Raw.Case257.plan Raw.Case257.pivots
    (by decide +kernel) Raw.Case257.closed

theorem closed258 : Excluded 258 259 :=
  single ⟨258,by decide⟩ Raw.Case258.plan Raw.Case258.pivots
    (by decide +kernel) Raw.Case258.closed

theorem closed259 : Excluded 259 260 :=
  single ⟨259,by decide⟩ Raw.Case259.plan Raw.Case259.pivots
    (by decide +kernel) Raw.Case259.closed

theorem closed260 : Excluded 260 261 :=
  single ⟨260,by decide⟩ Raw.Case260.plan Raw.Case260.pivots
    (by decide +kernel) Raw.Case260.closed

theorem closed261 : Excluded 261 262 :=
  single ⟨261,by decide⟩ Raw.Case261.plan Raw.Case261.pivots
    (by decide +kernel) Raw.Case261.closed

theorem closed262 : Excluded 262 263 :=
  single ⟨262,by decide⟩ Raw.Case262.plan Raw.Case262.pivots
    (by decide +kernel) Raw.Case262.closed

theorem closed263 : Excluded 263 264 :=
  single ⟨263,by decide⟩ Raw.Case263.plan Raw.Case263.pivots
    (by decide +kernel) Raw.Case263.closed

theorem interval252 : Excluded 252 264 :=
  (Excluded.join
    (Excluded.join
    (Excluded.join
    (Excluded.join closed252 closed253)
    (Excluded.join closed254 closed255))
    (Excluded.join
    (Excluded.join closed256 closed257)
    (Excluded.join closed258 closed259)))
    (Excluded.join
    (Excluded.join closed260 closed261)
    (Excluded.join closed262 closed263)))

end RankCompetition.NR01.Gale.Sweep
