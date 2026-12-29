module

public import RankCompetition.NR01.GaleSweepInterval
public import RankCompetition.NR01.GaleSweepCase048
public import RankCompetition.NR01.GaleSweepCase049
public import RankCompetition.NR01.GaleSweepCase050
public import RankCompetition.NR01.GaleSweepCase051
public import RankCompetition.NR01.GaleSweepCase052
public import RankCompetition.NR01.GaleSweepCase053
public import RankCompetition.NR01.GaleSweepCase054
public import RankCompetition.NR01.GaleSweepCase055
public import RankCompetition.NR01.GaleSweepCase056
public import RankCompetition.NR01.GaleSweepCase057
public import RankCompetition.NR01.GaleSweepCase058
public import RankCompetition.NR01.GaleSweepCase059

/-!
Checked adjacency and terminal obstructions for the half-open roster interval [48, 60).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Sweep

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem closed048 : Excluded 48 49 :=
  single ⟨48,by decide⟩ Raw.Case048.plan Raw.Case048.pivots
    (by decide +kernel) Raw.Case048.closed

theorem closed049 : Excluded 49 50 :=
  single ⟨49,by decide⟩ Raw.Case049.plan Raw.Case049.pivots
    (by decide +kernel) Raw.Case049.closed

theorem closed050 : Excluded 50 51 :=
  single ⟨50,by decide⟩ Raw.Case050.plan Raw.Case050.pivots
    (by decide +kernel) Raw.Case050.closed

theorem closed051 : Excluded 51 52 :=
  single ⟨51,by decide⟩ Raw.Case051.plan Raw.Case051.pivots
    (by decide +kernel) Raw.Case051.closed

theorem closed052 : Excluded 52 53 :=
  single ⟨52,by decide⟩ Raw.Case052.plan Raw.Case052.pivots
    (by decide +kernel) Raw.Case052.closed

theorem closed053 : Excluded 53 54 :=
  single ⟨53,by decide⟩ Raw.Case053.plan Raw.Case053.pivots
    (by decide +kernel) Raw.Case053.closed

theorem closed054 : Excluded 54 55 :=
  single ⟨54,by decide⟩ Raw.Case054.plan Raw.Case054.pivots
    (by decide +kernel) Raw.Case054.closed

theorem closed055 : Excluded 55 56 :=
  single ⟨55,by decide⟩ Raw.Case055.plan Raw.Case055.pivots
    (by decide +kernel) Raw.Case055.closed

theorem closed056 : Excluded 56 57 :=
  single ⟨56,by decide⟩ Raw.Case056.plan Raw.Case056.pivots
    (by decide +kernel) Raw.Case056.closed

theorem closed057 : Excluded 57 58 :=
  single ⟨57,by decide⟩ Raw.Case057.plan Raw.Case057.pivots
    (by decide +kernel) Raw.Case057.closed

theorem closed058 : Excluded 58 59 :=
  single ⟨58,by decide⟩ Raw.Case058.plan Raw.Case058.pivots
    (by decide +kernel) Raw.Case058.closed

theorem closed059 : Excluded 59 60 :=
  single ⟨59,by decide⟩ Raw.Case059.plan Raw.Case059.pivots
    (by decide +kernel) Raw.Case059.closed

theorem interval048 : Excluded 48 60 :=
  (Excluded.join
    (Excluded.join
    (Excluded.join
    (Excluded.join closed048 closed049)
    (Excluded.join closed050 closed051))
    (Excluded.join
    (Excluded.join closed052 closed053)
    (Excluded.join closed054 closed055)))
    (Excluded.join
    (Excluded.join closed056 closed057)
    (Excluded.join closed058 closed059)))

end RankCompetition.NR01.Gale.Sweep
