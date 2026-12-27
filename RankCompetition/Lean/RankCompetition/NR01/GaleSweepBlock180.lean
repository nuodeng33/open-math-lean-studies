module

public import RankCompetition.NR01.GaleSweepInterval
public import RankCompetition.NR01.GaleSweepCase180
public import RankCompetition.NR01.GaleSweepCase181
public import RankCompetition.NR01.GaleSweepCase182
public import RankCompetition.NR01.GaleSweepCase183
public import RankCompetition.NR01.GaleSweepCase184
public import RankCompetition.NR01.GaleSweepCase185
public import RankCompetition.NR01.GaleSweepCase186
public import RankCompetition.NR01.GaleSweepCase187
public import RankCompetition.NR01.GaleSweepCase188
public import RankCompetition.NR01.GaleSweepCase189
public import RankCompetition.NR01.GaleSweepCase190
public import RankCompetition.NR01.GaleSweepCase191

/-!
Checked adjacency and terminal obstructions for the half-open roster interval [180, 192).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Sweep

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem closed180 : Excluded 180 181 :=
  single ⟨180,by decide⟩ Raw.Case180.plan Raw.Case180.pivots
    (by decide +kernel) Raw.Case180.closed

theorem closed181 : Excluded 181 182 :=
  single ⟨181,by decide⟩ Raw.Case181.plan Raw.Case181.pivots
    (by decide +kernel) Raw.Case181.closed

theorem closed182 : Excluded 182 183 :=
  single ⟨182,by decide⟩ Raw.Case182.plan Raw.Case182.pivots
    (by decide +kernel) Raw.Case182.closed

theorem closed183 : Excluded 183 184 :=
  single ⟨183,by decide⟩ Raw.Case183.plan Raw.Case183.pivots
    (by decide +kernel) Raw.Case183.closed

theorem closed184 : Excluded 184 185 :=
  single ⟨184,by decide⟩ Raw.Case184.plan Raw.Case184.pivots
    (by decide +kernel) Raw.Case184.closed

theorem closed185 : Excluded 185 186 :=
  single ⟨185,by decide⟩ Raw.Case185.plan Raw.Case185.pivots
    (by decide +kernel) Raw.Case185.closed

theorem closed186 : Excluded 186 187 :=
  single ⟨186,by decide⟩ Raw.Case186.plan Raw.Case186.pivots
    (by decide +kernel) Raw.Case186.closed

theorem closed187 : Excluded 187 188 :=
  single ⟨187,by decide⟩ Raw.Case187.plan Raw.Case187.pivots
    (by decide +kernel) Raw.Case187.closed

theorem closed188 : Excluded 188 189 :=
  single ⟨188,by decide⟩ Raw.Case188.plan Raw.Case188.pivots
    (by decide +kernel) Raw.Case188.closed

theorem closed189 : Excluded 189 190 :=
  single ⟨189,by decide⟩ Raw.Case189.plan Raw.Case189.pivots
    (by decide +kernel) Raw.Case189.closed

theorem closed190 : Excluded 190 191 :=
  single ⟨190,by decide⟩ Raw.Case190.plan Raw.Case190.pivots
    (by decide +kernel) Raw.Case190.closed

theorem closed191 : Excluded 191 192 :=
  single ⟨191,by decide⟩ Raw.Case191.plan Raw.Case191.pivots
    (by decide +kernel) Raw.Case191.closed

theorem interval180 : Excluded 180 192 :=
  (Excluded.join
    (Excluded.join
    (Excluded.join
    (Excluded.join closed180 closed181)
    (Excluded.join closed182 closed183))
    (Excluded.join
    (Excluded.join closed184 closed185)
    (Excluded.join closed186 closed187)))
    (Excluded.join
    (Excluded.join closed188 closed189)
    (Excluded.join closed190 closed191)))

end RankCompetition.NR01.Gale.Sweep
