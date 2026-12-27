module

public import RankCompetition.NR01.GaleSweepInterval
public import RankCompetition.NR01.GaleSweepCase204
public import RankCompetition.NR01.GaleSweepCase205
public import RankCompetition.NR01.GaleSweepCase206
public import RankCompetition.NR01.GaleSweepCase207
public import RankCompetition.NR01.GaleSweepCase208
public import RankCompetition.NR01.GaleSweepCase209
public import RankCompetition.NR01.GaleSweepCase210
public import RankCompetition.NR01.GaleSweepCase211
public import RankCompetition.NR01.GaleSweepCase212
public import RankCompetition.NR01.GaleSweepCase213
public import RankCompetition.NR01.GaleSweepCase214
public import RankCompetition.NR01.GaleSweepCase215

/-!
Checked adjacency and terminal obstructions for the half-open roster interval [204, 216).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Sweep

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem closed204 : Excluded 204 205 :=
  single ⟨204,by decide⟩ Raw.Case204.plan Raw.Case204.pivots
    (by decide +kernel) Raw.Case204.closed

theorem closed205 : Excluded 205 206 :=
  single ⟨205,by decide⟩ Raw.Case205.plan Raw.Case205.pivots
    (by decide +kernel) Raw.Case205.closed

theorem closed206 : Excluded 206 207 :=
  single ⟨206,by decide⟩ Raw.Case206.plan Raw.Case206.pivots
    (by decide +kernel) Raw.Case206.closed

theorem closed207 : Excluded 207 208 :=
  single ⟨207,by decide⟩ Raw.Case207.plan Raw.Case207.pivots
    (by decide +kernel) Raw.Case207.closed

theorem closed208 : Excluded 208 209 :=
  single ⟨208,by decide⟩ Raw.Case208.plan Raw.Case208.pivots
    (by decide +kernel) Raw.Case208.closed

theorem closed209 : Excluded 209 210 :=
  single ⟨209,by decide⟩ Raw.Case209.plan Raw.Case209.pivots
    (by decide +kernel) Raw.Case209.closed

theorem closed210 : Excluded 210 211 :=
  single ⟨210,by decide⟩ Raw.Case210.plan Raw.Case210.pivots
    (by decide +kernel) Raw.Case210.closed

theorem closed211 : Excluded 211 212 :=
  single ⟨211,by decide⟩ Raw.Case211.plan Raw.Case211.pivots
    (by decide +kernel) Raw.Case211.closed

theorem closed212 : Excluded 212 213 :=
  single ⟨212,by decide⟩ Raw.Case212.plan Raw.Case212.pivots
    (by decide +kernel) Raw.Case212.closed

theorem closed213 : Excluded 213 214 :=
  single ⟨213,by decide⟩ Raw.Case213.plan Raw.Case213.pivots
    (by decide +kernel) Raw.Case213.closed

theorem closed214 : Excluded 214 215 :=
  single ⟨214,by decide⟩ Raw.Case214.plan Raw.Case214.pivots
    (by decide +kernel) Raw.Case214.closed

theorem closed215 : Excluded 215 216 :=
  single ⟨215,by decide⟩ Raw.Case215.plan Raw.Case215.pivots
    (by decide +kernel) Raw.Case215.closed

theorem interval204 : Excluded 204 216 :=
  (Excluded.join
    (Excluded.join
    (Excluded.join
    (Excluded.join closed204 closed205)
    (Excluded.join closed206 closed207))
    (Excluded.join
    (Excluded.join closed208 closed209)
    (Excluded.join closed210 closed211)))
    (Excluded.join
    (Excluded.join closed212 closed213)
    (Excluded.join closed214 closed215)))

end RankCompetition.NR01.Gale.Sweep
