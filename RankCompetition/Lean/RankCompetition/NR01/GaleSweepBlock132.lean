module

public import RankCompetition.NR01.GaleSweepInterval
public import RankCompetition.NR01.GaleSweepCase132
public import RankCompetition.NR01.GaleSweepCase133
public import RankCompetition.NR01.GaleSweepCase134
public import RankCompetition.NR01.GaleSweepCase135
public import RankCompetition.NR01.GaleSweepCase136
public import RankCompetition.NR01.GaleSweepCase137
public import RankCompetition.NR01.GaleSweepCase138
public import RankCompetition.NR01.GaleSweepCase139
public import RankCompetition.NR01.GaleSweepCase140
public import RankCompetition.NR01.GaleSweepCase141
public import RankCompetition.NR01.GaleSweepCase142
public import RankCompetition.NR01.GaleSweepCase143

/-!
Checked adjacency and terminal obstructions for the half-open roster interval [132, 144).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Sweep

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem closed132 : Excluded 132 133 :=
  single ⟨132,by decide⟩ Raw.Case132.plan Raw.Case132.pivots
    (by decide +kernel) Raw.Case132.closed

theorem closed133 : Excluded 133 134 :=
  single ⟨133,by decide⟩ Raw.Case133.plan Raw.Case133.pivots
    (by decide +kernel) Raw.Case133.closed

theorem closed134 : Excluded 134 135 :=
  single ⟨134,by decide⟩ Raw.Case134.plan Raw.Case134.pivots
    (by decide +kernel) Raw.Case134.closed

theorem closed135 : Excluded 135 136 :=
  single ⟨135,by decide⟩ Raw.Case135.plan Raw.Case135.pivots
    (by decide +kernel) Raw.Case135.closed

theorem closed136 : Excluded 136 137 :=
  single ⟨136,by decide⟩ Raw.Case136.plan Raw.Case136.pivots
    (by decide +kernel) Raw.Case136.closed

theorem closed137 : Excluded 137 138 :=
  single ⟨137,by decide⟩ Raw.Case137.plan Raw.Case137.pivots
    (by decide +kernel) Raw.Case137.closed

theorem closed138 : Excluded 138 139 :=
  single ⟨138,by decide⟩ Raw.Case138.plan Raw.Case138.pivots
    (by decide +kernel) Raw.Case138.closed

theorem closed139 : Excluded 139 140 :=
  single ⟨139,by decide⟩ Raw.Case139.plan Raw.Case139.pivots
    (by decide +kernel) Raw.Case139.closed

theorem closed140 : Excluded 140 141 :=
  single ⟨140,by decide⟩ Raw.Case140.plan Raw.Case140.pivots
    (by decide +kernel) Raw.Case140.closed

theorem closed141 : Excluded 141 142 :=
  single ⟨141,by decide⟩ Raw.Case141.plan Raw.Case141.pivots
    (by decide +kernel) Raw.Case141.closed

theorem closed142 : Excluded 142 143 :=
  single ⟨142,by decide⟩ Raw.Case142.plan Raw.Case142.pivots
    (by decide +kernel) Raw.Case142.closed

theorem closed143 : Excluded 143 144 :=
  single ⟨143,by decide⟩ Raw.Case143.plan Raw.Case143.pivots
    (by decide +kernel) Raw.Case143.closed

theorem interval132 : Excluded 132 144 :=
  (Excluded.join
    (Excluded.join
    (Excluded.join
    (Excluded.join closed132 closed133)
    (Excluded.join closed134 closed135))
    (Excluded.join
    (Excluded.join closed136 closed137)
    (Excluded.join closed138 closed139)))
    (Excluded.join
    (Excluded.join closed140 closed141)
    (Excluded.join closed142 closed143)))

end RankCompetition.NR01.Gale.Sweep
