module

public import RankCompetition.NR01.GaleSweepInterval
public import RankCompetition.NR01.GaleSweepCase036
public import RankCompetition.NR01.GaleSweepCase037
public import RankCompetition.NR01.GaleSweepCase038
public import RankCompetition.NR01.GaleSweepCase039
public import RankCompetition.NR01.GaleSweepCase040
public import RankCompetition.NR01.GaleSweepCase041
public import RankCompetition.NR01.GaleSweepCase042
public import RankCompetition.NR01.GaleSweepCase043
public import RankCompetition.NR01.GaleSweepCase044
public import RankCompetition.NR01.GaleSweepCase045
public import RankCompetition.NR01.GaleSweepCase046
public import RankCompetition.NR01.GaleSweepCase047

/-!
Checked adjacency and terminal obstructions for the half-open roster interval [36, 48).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Sweep

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem closed036 : Excluded 36 37 :=
  single ⟨36,by decide⟩ Raw.Case036.plan Raw.Case036.pivots
    (by decide +kernel) Raw.Case036.closed

theorem closed037 : Excluded 37 38 :=
  single ⟨37,by decide⟩ Raw.Case037.plan Raw.Case037.pivots
    (by decide +kernel) Raw.Case037.closed

theorem closed038 : Excluded 38 39 :=
  single ⟨38,by decide⟩ Raw.Case038.plan Raw.Case038.pivots
    (by decide +kernel) Raw.Case038.closed

theorem closed039 : Excluded 39 40 :=
  single ⟨39,by decide⟩ Raw.Case039.plan Raw.Case039.pivots
    (by decide +kernel) Raw.Case039.closed

theorem closed040 : Excluded 40 41 :=
  single ⟨40,by decide⟩ Raw.Case040.plan Raw.Case040.pivots
    (by decide +kernel) Raw.Case040.closed

theorem closed041 : Excluded 41 42 :=
  single ⟨41,by decide⟩ Raw.Case041.plan Raw.Case041.pivots
    (by decide +kernel) Raw.Case041.closed

theorem closed042 : Excluded 42 43 :=
  single ⟨42,by decide⟩ Raw.Case042.plan Raw.Case042.pivots
    (by decide +kernel) Raw.Case042.closed

theorem closed043 : Excluded 43 44 :=
  single ⟨43,by decide⟩ Raw.Case043.plan Raw.Case043.pivots
    (by decide +kernel) Raw.Case043.closed

theorem closed044 : Excluded 44 45 :=
  single ⟨44,by decide⟩ Raw.Case044.plan Raw.Case044.pivots
    (by decide +kernel) Raw.Case044.closed

theorem closed045 : Excluded 45 46 :=
  single ⟨45,by decide⟩ Raw.Case045.plan Raw.Case045.pivots
    (by decide +kernel) Raw.Case045.closed

theorem closed046 : Excluded 46 47 :=
  single ⟨46,by decide⟩ Raw.Case046.plan Raw.Case046.pivots
    (by decide +kernel) Raw.Case046.closed

theorem closed047 : Excluded 47 48 :=
  single ⟨47,by decide⟩ Raw.Case047.plan Raw.Case047.pivots
    (by decide +kernel) Raw.Case047.closed

theorem interval036 : Excluded 36 48 :=
  (Excluded.join
    (Excluded.join
    (Excluded.join
    (Excluded.join closed036 closed037)
    (Excluded.join closed038 closed039))
    (Excluded.join
    (Excluded.join closed040 closed041)
    (Excluded.join closed042 closed043)))
    (Excluded.join
    (Excluded.join closed044 closed045)
    (Excluded.join closed046 closed047)))

end RankCompetition.NR01.Gale.Sweep
