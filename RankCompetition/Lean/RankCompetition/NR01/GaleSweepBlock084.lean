module

public import RankCompetition.NR01.GaleSweepInterval
public import RankCompetition.NR01.GaleSweepCase084
public import RankCompetition.NR01.GaleSweepCase085
public import RankCompetition.NR01.GaleSweepCase086
public import RankCompetition.NR01.GaleSweepCase087
public import RankCompetition.NR01.GaleSweepCase088
public import RankCompetition.NR01.GaleSweepCase089
public import RankCompetition.NR01.GaleSweepCase090
public import RankCompetition.NR01.GaleSweepCase091
public import RankCompetition.NR01.GaleSweepCase092
public import RankCompetition.NR01.GaleSweepCase093
public import RankCompetition.NR01.GaleSweepCase094
public import RankCompetition.NR01.GaleSweepCase095

/-!
Checked adjacency and terminal obstructions for the half-open roster interval [84, 96).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Sweep

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem closed084 : Excluded 84 85 :=
  single ⟨84,by decide⟩ Raw.Case084.plan Raw.Case084.pivots
    (by decide +kernel) Raw.Case084.closed

theorem closed085 : Excluded 85 86 :=
  single ⟨85,by decide⟩ Raw.Case085.plan Raw.Case085.pivots
    (by decide +kernel) Raw.Case085.closed

theorem closed086 : Excluded 86 87 :=
  single ⟨86,by decide⟩ Raw.Case086.plan Raw.Case086.pivots
    (by decide +kernel) Raw.Case086.closed

theorem closed087 : Excluded 87 88 :=
  single ⟨87,by decide⟩ Raw.Case087.plan Raw.Case087.pivots
    (by decide +kernel) Raw.Case087.closed

theorem closed088 : Excluded 88 89 :=
  single ⟨88,by decide⟩ Raw.Case088.plan Raw.Case088.pivots
    (by decide +kernel) Raw.Case088.closed

theorem closed089 : Excluded 89 90 :=
  single ⟨89,by decide⟩ Raw.Case089.plan Raw.Case089.pivots
    (by decide +kernel) Raw.Case089.closed

theorem closed090 : Excluded 90 91 :=
  single ⟨90,by decide⟩ Raw.Case090.plan Raw.Case090.pivots
    (by decide +kernel) Raw.Case090.closed

theorem closed091 : Excluded 91 92 :=
  single ⟨91,by decide⟩ Raw.Case091.plan Raw.Case091.pivots
    (by decide +kernel) Raw.Case091.closed

theorem closed092 : Excluded 92 93 :=
  single ⟨92,by decide⟩ Raw.Case092.plan Raw.Case092.pivots
    (by decide +kernel) Raw.Case092.closed

theorem closed093 : Excluded 93 94 :=
  single ⟨93,by decide⟩ Raw.Case093.plan Raw.Case093.pivots
    (by decide +kernel) Raw.Case093.closed

theorem closed094 : Excluded 94 95 :=
  single ⟨94,by decide⟩ Raw.Case094.plan Raw.Case094.pivots
    (by decide +kernel) Raw.Case094.closed

theorem closed095 : Excluded 95 96 :=
  single ⟨95,by decide⟩ Raw.Case095.plan Raw.Case095.pivots
    (by decide +kernel) Raw.Case095.closed

theorem interval084 : Excluded 84 96 :=
  (Excluded.join
    (Excluded.join
    (Excluded.join
    (Excluded.join closed084 closed085)
    (Excluded.join closed086 closed087))
    (Excluded.join
    (Excluded.join closed088 closed089)
    (Excluded.join closed090 closed091)))
    (Excluded.join
    (Excluded.join closed092 closed093)
    (Excluded.join closed094 closed095)))

end RankCompetition.NR01.Gale.Sweep
