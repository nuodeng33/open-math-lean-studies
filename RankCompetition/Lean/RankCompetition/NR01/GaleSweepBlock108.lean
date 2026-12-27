module

public import RankCompetition.NR01.GaleSweepInterval
public import RankCompetition.NR01.GaleSweepCase108
public import RankCompetition.NR01.GaleSweepCase109
public import RankCompetition.NR01.GaleSweepCase110
public import RankCompetition.NR01.GaleSweepCase111
public import RankCompetition.NR01.GaleSweepCase112
public import RankCompetition.NR01.GaleSweepCase113
public import RankCompetition.NR01.GaleSweepCase114
public import RankCompetition.NR01.GaleSweepCase115
public import RankCompetition.NR01.GaleSweepCase116
public import RankCompetition.NR01.GaleSweepCase117
public import RankCompetition.NR01.GaleSweepCase118
public import RankCompetition.NR01.GaleSweepCase119

/-!
Checked adjacency and terminal obstructions for the half-open roster interval [108, 120).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Sweep

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem closed108 : Excluded 108 109 :=
  single ⟨108,by decide⟩ Raw.Case108.plan Raw.Case108.pivots
    (by decide +kernel) Raw.Case108.closed

theorem closed109 : Excluded 109 110 :=
  single ⟨109,by decide⟩ Raw.Case109.plan Raw.Case109.pivots
    (by decide +kernel) Raw.Case109.closed

theorem closed110 : Excluded 110 111 :=
  single ⟨110,by decide⟩ Raw.Case110.plan Raw.Case110.pivots
    (by decide +kernel) Raw.Case110.closed

theorem closed111 : Excluded 111 112 :=
  single ⟨111,by decide⟩ Raw.Case111.plan Raw.Case111.pivots
    (by decide +kernel) Raw.Case111.closed

theorem closed112 : Excluded 112 113 :=
  single ⟨112,by decide⟩ Raw.Case112.plan Raw.Case112.pivots
    (by decide +kernel) Raw.Case112.closed

theorem closed113 : Excluded 113 114 :=
  single ⟨113,by decide⟩ Raw.Case113.plan Raw.Case113.pivots
    (by decide +kernel) Raw.Case113.closed

theorem closed114 : Excluded 114 115 :=
  single ⟨114,by decide⟩ Raw.Case114.plan Raw.Case114.pivots
    (by decide +kernel) Raw.Case114.closed

theorem closed115 : Excluded 115 116 :=
  single ⟨115,by decide⟩ Raw.Case115.plan Raw.Case115.pivots
    (by decide +kernel) Raw.Case115.closed

theorem closed116 : Excluded 116 117 :=
  single ⟨116,by decide⟩ Raw.Case116.plan Raw.Case116.pivots
    (by decide +kernel) Raw.Case116.closed

theorem closed117 : Excluded 117 118 :=
  single ⟨117,by decide⟩ Raw.Case117.plan Raw.Case117.pivots
    (by decide +kernel) Raw.Case117.closed

theorem closed118 : Excluded 118 119 :=
  single ⟨118,by decide⟩ Raw.Case118.plan Raw.Case118.pivots
    (by decide +kernel) Raw.Case118.closed

theorem closed119 : Excluded 119 120 :=
  single ⟨119,by decide⟩ Raw.Case119.plan Raw.Case119.pivots
    (by decide +kernel) Raw.Case119.closed

theorem interval108 : Excluded 108 120 :=
  (Excluded.join
    (Excluded.join
    (Excluded.join
    (Excluded.join closed108 closed109)
    (Excluded.join closed110 closed111))
    (Excluded.join
    (Excluded.join closed112 closed113)
    (Excluded.join closed114 closed115)))
    (Excluded.join
    (Excluded.join closed116 closed117)
    (Excluded.join closed118 closed119)))

end RankCompetition.NR01.Gale.Sweep
