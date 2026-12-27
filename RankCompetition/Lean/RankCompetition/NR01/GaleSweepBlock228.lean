module

public import RankCompetition.NR01.GaleSweepInterval
public import RankCompetition.NR01.GaleSweepCase228
public import RankCompetition.NR01.GaleSweepCase229
public import RankCompetition.NR01.GaleSweepCase230
public import RankCompetition.NR01.GaleSweepCase231
public import RankCompetition.NR01.GaleSweepCase232
public import RankCompetition.NR01.GaleSweepCase233
public import RankCompetition.NR01.GaleSweepCase234
public import RankCompetition.NR01.GaleSweepCase235
public import RankCompetition.NR01.GaleSweepCase236
public import RankCompetition.NR01.GaleSweepCase237
public import RankCompetition.NR01.GaleSweepCase238
public import RankCompetition.NR01.GaleSweepCase239

/-!
Checked adjacency and terminal obstructions for the half-open roster interval [228, 240).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Sweep

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem closed228 : Excluded 228 229 :=
  single ⟨228,by decide⟩ Raw.Case228.plan Raw.Case228.pivots
    (by decide +kernel) Raw.Case228.closed

theorem closed229 : Excluded 229 230 :=
  single ⟨229,by decide⟩ Raw.Case229.plan Raw.Case229.pivots
    (by decide +kernel) Raw.Case229.closed

theorem closed230 : Excluded 230 231 :=
  single ⟨230,by decide⟩ Raw.Case230.plan Raw.Case230.pivots
    (by decide +kernel) Raw.Case230.closed

theorem closed231 : Excluded 231 232 :=
  single ⟨231,by decide⟩ Raw.Case231.plan Raw.Case231.pivots
    (by decide +kernel) Raw.Case231.closed

theorem closed232 : Excluded 232 233 :=
  single ⟨232,by decide⟩ Raw.Case232.plan Raw.Case232.pivots
    (by decide +kernel) Raw.Case232.closed

theorem closed233 : Excluded 233 234 :=
  single ⟨233,by decide⟩ Raw.Case233.plan Raw.Case233.pivots
    (by decide +kernel) Raw.Case233.closed

theorem closed234 : Excluded 234 235 :=
  single ⟨234,by decide⟩ Raw.Case234.plan Raw.Case234.pivots
    (by decide +kernel) Raw.Case234.closed

theorem closed235 : Excluded 235 236 :=
  single ⟨235,by decide⟩ Raw.Case235.plan Raw.Case235.pivots
    (by decide +kernel) Raw.Case235.closed

theorem closed236 : Excluded 236 237 :=
  single ⟨236,by decide⟩ Raw.Case236.plan Raw.Case236.pivots
    (by decide +kernel) Raw.Case236.closed

theorem closed237 : Excluded 237 238 :=
  single ⟨237,by decide⟩ Raw.Case237.plan Raw.Case237.pivots
    (by decide +kernel) Raw.Case237.closed

theorem closed238 : Excluded 238 239 :=
  single ⟨238,by decide⟩ Raw.Case238.plan Raw.Case238.pivots
    (by decide +kernel) Raw.Case238.closed

theorem closed239 : Excluded 239 240 :=
  single ⟨239,by decide⟩ Raw.Case239.plan Raw.Case239.pivots
    (by decide +kernel) Raw.Case239.closed

theorem interval228 : Excluded 228 240 :=
  (Excluded.join
    (Excluded.join
    (Excluded.join
    (Excluded.join closed228 closed229)
    (Excluded.join closed230 closed231))
    (Excluded.join
    (Excluded.join closed232 closed233)
    (Excluded.join closed234 closed235)))
    (Excluded.join
    (Excluded.join closed236 closed237)
    (Excluded.join closed238 closed239)))

end RankCompetition.NR01.Gale.Sweep
