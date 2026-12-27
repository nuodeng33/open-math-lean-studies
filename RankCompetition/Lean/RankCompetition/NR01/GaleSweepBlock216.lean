module

public import RankCompetition.NR01.GaleSweepInterval
public import RankCompetition.NR01.GaleSweepCase216
public import RankCompetition.NR01.GaleSweepCase217
public import RankCompetition.NR01.GaleSweepCase218
public import RankCompetition.NR01.GaleSweepCase219
public import RankCompetition.NR01.GaleSweepCase220
public import RankCompetition.NR01.GaleSweepCase221
public import RankCompetition.NR01.GaleSweepCase222
public import RankCompetition.NR01.GaleSweepCase223
public import RankCompetition.NR01.GaleSweepCase224
public import RankCompetition.NR01.GaleSweepCase225
public import RankCompetition.NR01.GaleSweepCase226
public import RankCompetition.NR01.GaleSweepCase227

/-!
Checked adjacency and terminal obstructions for the half-open roster interval [216, 228).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Sweep

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem closed216 : Excluded 216 217 :=
  single ⟨216,by decide⟩ Raw.Case216.plan Raw.Case216.pivots
    (by decide +kernel) Raw.Case216.closed

theorem closed217 : Excluded 217 218 :=
  single ⟨217,by decide⟩ Raw.Case217.plan Raw.Case217.pivots
    (by decide +kernel) Raw.Case217.closed

theorem closed218 : Excluded 218 219 :=
  single ⟨218,by decide⟩ Raw.Case218.plan Raw.Case218.pivots
    (by decide +kernel) Raw.Case218.closed

theorem closed219 : Excluded 219 220 :=
  single ⟨219,by decide⟩ Raw.Case219.plan Raw.Case219.pivots
    (by decide +kernel) Raw.Case219.closed

theorem closed220 : Excluded 220 221 :=
  single ⟨220,by decide⟩ Raw.Case220.plan Raw.Case220.pivots
    (by decide +kernel) Raw.Case220.closed

theorem closed221 : Excluded 221 222 :=
  single ⟨221,by decide⟩ Raw.Case221.plan Raw.Case221.pivots
    (by decide +kernel) Raw.Case221.closed

theorem closed222 : Excluded 222 223 :=
  single ⟨222,by decide⟩ Raw.Case222.plan Raw.Case222.pivots
    (by decide +kernel) Raw.Case222.closed

theorem closed223 : Excluded 223 224 :=
  single ⟨223,by decide⟩ Raw.Case223.plan Raw.Case223.pivots
    (by decide +kernel) Raw.Case223.closed

theorem closed224 : Excluded 224 225 :=
  single ⟨224,by decide⟩ Raw.Case224.plan Raw.Case224.pivots
    (by decide +kernel) Raw.Case224.closed

theorem closed225 : Excluded 225 226 :=
  single ⟨225,by decide⟩ Raw.Case225.plan Raw.Case225.pivots
    (by decide +kernel) Raw.Case225.closed

theorem closed226 : Excluded 226 227 :=
  single ⟨226,by decide⟩ Raw.Case226.plan Raw.Case226.pivots
    (by decide +kernel) Raw.Case226.closed

theorem closed227 : Excluded 227 228 :=
  single ⟨227,by decide⟩ Raw.Case227.plan Raw.Case227.pivots
    (by decide +kernel) Raw.Case227.closed

theorem interval216 : Excluded 216 228 :=
  (Excluded.join
    (Excluded.join
    (Excluded.join
    (Excluded.join closed216 closed217)
    (Excluded.join closed218 closed219))
    (Excluded.join
    (Excluded.join closed220 closed221)
    (Excluded.join closed222 closed223)))
    (Excluded.join
    (Excluded.join closed224 closed225)
    (Excluded.join closed226 closed227)))

end RankCompetition.NR01.Gale.Sweep
