module

public import RankCompetition.NR01.GaleSweepInterval
public import RankCompetition.NR01.GaleSweepCase144
public import RankCompetition.NR01.GaleSweepCase145
public import RankCompetition.NR01.GaleSweepCase146
public import RankCompetition.NR01.GaleSweepCase147
public import RankCompetition.NR01.GaleSweepCase148
public import RankCompetition.NR01.GaleSweepCase149
public import RankCompetition.NR01.GaleSweepCase150
public import RankCompetition.NR01.GaleSweepCase151
public import RankCompetition.NR01.GaleSweepCase152
public import RankCompetition.NR01.GaleSweepCase153
public import RankCompetition.NR01.GaleSweepCase154
public import RankCompetition.NR01.GaleSweepCase155

/-!
Checked adjacency and terminal obstructions for the half-open roster interval [144, 156).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Sweep

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem closed144 : Excluded 144 145 :=
  single ⟨144,by decide⟩ Raw.Case144.plan Raw.Case144.pivots
    (by decide +kernel) Raw.Case144.closed

theorem closed145 : Excluded 145 146 :=
  single ⟨145,by decide⟩ Raw.Case145.plan Raw.Case145.pivots
    (by decide +kernel) Raw.Case145.closed

theorem closed146 : Excluded 146 147 :=
  single ⟨146,by decide⟩ Raw.Case146.plan Raw.Case146.pivots
    (by decide +kernel) Raw.Case146.closed

theorem closed147 : Excluded 147 148 :=
  single ⟨147,by decide⟩ Raw.Case147.plan Raw.Case147.pivots
    (by decide +kernel) Raw.Case147.closed

theorem closed148 : Excluded 148 149 :=
  single ⟨148,by decide⟩ Raw.Case148.plan Raw.Case148.pivots
    (by decide +kernel) Raw.Case148.closed

theorem closed149 : Excluded 149 150 :=
  single ⟨149,by decide⟩ Raw.Case149.plan Raw.Case149.pivots
    (by decide +kernel) Raw.Case149.closed

theorem closed150 : Excluded 150 151 :=
  single ⟨150,by decide⟩ Raw.Case150.plan Raw.Case150.pivots
    (by decide +kernel) Raw.Case150.closed

theorem closed151 : Excluded 151 152 :=
  single ⟨151,by decide⟩ Raw.Case151.plan Raw.Case151.pivots
    (by decide +kernel) Raw.Case151.closed

theorem closed152 : Excluded 152 153 :=
  single ⟨152,by decide⟩ Raw.Case152.plan Raw.Case152.pivots
    (by decide +kernel) Raw.Case152.closed

theorem closed153 : Excluded 153 154 :=
  single ⟨153,by decide⟩ Raw.Case153.plan Raw.Case153.pivots
    (by decide +kernel) Raw.Case153.closed

theorem closed154 : Excluded 154 155 :=
  single ⟨154,by decide⟩ Raw.Case154.plan Raw.Case154.pivots
    (by decide +kernel) Raw.Case154.closed

theorem closed155 : Excluded 155 156 :=
  single ⟨155,by decide⟩ Raw.Case155.plan Raw.Case155.pivots
    (by decide +kernel) Raw.Case155.closed

theorem interval144 : Excluded 144 156 :=
  (Excluded.join
    (Excluded.join
    (Excluded.join
    (Excluded.join closed144 closed145)
    (Excluded.join closed146 closed147))
    (Excluded.join
    (Excluded.join closed148 closed149)
    (Excluded.join closed150 closed151)))
    (Excluded.join
    (Excluded.join closed152 closed153)
    (Excluded.join closed154 closed155)))

end RankCompetition.NR01.Gale.Sweep
