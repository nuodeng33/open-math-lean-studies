module

public import RankCompetition.NR01.GaleSweepInterval
public import RankCompetition.NR01.GaleSweepCase156
public import RankCompetition.NR01.GaleSweepCase157
public import RankCompetition.NR01.GaleSweepCase158
public import RankCompetition.NR01.GaleSweepCase159
public import RankCompetition.NR01.GaleSweepCase160
public import RankCompetition.NR01.GaleSweepCase161
public import RankCompetition.NR01.GaleSweepCase162
public import RankCompetition.NR01.GaleSweepCase163
public import RankCompetition.NR01.GaleSweepCase164
public import RankCompetition.NR01.GaleSweepCase165
public import RankCompetition.NR01.GaleSweepCase166
public import RankCompetition.NR01.GaleSweepCase167

/-!
Checked adjacency and terminal obstructions for the half-open roster interval [156, 168).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Sweep

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem closed156 : Excluded 156 157 :=
  single ⟨156,by decide⟩ Raw.Case156.plan Raw.Case156.pivots
    (by decide +kernel) Raw.Case156.closed

theorem closed157 : Excluded 157 158 :=
  single ⟨157,by decide⟩ Raw.Case157.plan Raw.Case157.pivots
    (by decide +kernel) Raw.Case157.closed

theorem closed158 : Excluded 158 159 :=
  single ⟨158,by decide⟩ Raw.Case158.plan Raw.Case158.pivots
    (by decide +kernel) Raw.Case158.closed

theorem closed159 : Excluded 159 160 :=
  single ⟨159,by decide⟩ Raw.Case159.plan Raw.Case159.pivots
    (by decide +kernel) Raw.Case159.closed

theorem closed160 : Excluded 160 161 :=
  single ⟨160,by decide⟩ Raw.Case160.plan Raw.Case160.pivots
    (by decide +kernel) Raw.Case160.closed

theorem closed161 : Excluded 161 162 :=
  single ⟨161,by decide⟩ Raw.Case161.plan Raw.Case161.pivots
    (by decide +kernel) Raw.Case161.closed

theorem closed162 : Excluded 162 163 :=
  single ⟨162,by decide⟩ Raw.Case162.plan Raw.Case162.pivots
    (by decide +kernel) Raw.Case162.closed

theorem closed163 : Excluded 163 164 :=
  single ⟨163,by decide⟩ Raw.Case163.plan Raw.Case163.pivots
    (by decide +kernel) Raw.Case163.closed

theorem closed164 : Excluded 164 165 :=
  single ⟨164,by decide⟩ Raw.Case164.plan Raw.Case164.pivots
    (by decide +kernel) Raw.Case164.closed

theorem closed165 : Excluded 165 166 :=
  single ⟨165,by decide⟩ Raw.Case165.plan Raw.Case165.pivots
    (by decide +kernel) Raw.Case165.closed

theorem closed166 : Excluded 166 167 :=
  single ⟨166,by decide⟩ Raw.Case166.plan Raw.Case166.pivots
    (by decide +kernel) Raw.Case166.closed

theorem closed167 : Excluded 167 168 :=
  single ⟨167,by decide⟩ Raw.Case167.plan Raw.Case167.pivots
    (by decide +kernel) Raw.Case167.closed

theorem interval156 : Excluded 156 168 :=
  (Excluded.join
    (Excluded.join
    (Excluded.join
    (Excluded.join closed156 closed157)
    (Excluded.join closed158 closed159))
    (Excluded.join
    (Excluded.join closed160 closed161)
    (Excluded.join closed162 closed163)))
    (Excluded.join
    (Excluded.join closed164 closed165)
    (Excluded.join closed166 closed167)))

end RankCompetition.NR01.Gale.Sweep
