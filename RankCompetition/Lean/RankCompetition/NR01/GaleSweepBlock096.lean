module

public import RankCompetition.NR01.GaleSweepInterval
public import RankCompetition.NR01.GaleSweepCase096
public import RankCompetition.NR01.GaleSweepCase097
public import RankCompetition.NR01.GaleSweepCase098
public import RankCompetition.NR01.GaleSweepCase099
public import RankCompetition.NR01.GaleSweepCase100
public import RankCompetition.NR01.GaleSweepCase101
public import RankCompetition.NR01.GaleSweepCase102
public import RankCompetition.NR01.GaleSweepCase103
public import RankCompetition.NR01.GaleSweepCase104
public import RankCompetition.NR01.GaleSweepCase105
public import RankCompetition.NR01.GaleSweepCase106
public import RankCompetition.NR01.GaleSweepCase107

/-!
Checked adjacency and terminal obstructions for the half-open roster interval [96, 108).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Sweep

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem closed096 : Excluded 96 97 :=
  single ⟨96,by decide⟩ Raw.Case096.plan Raw.Case096.pivots
    (by decide +kernel) Raw.Case096.closed

theorem closed097 : Excluded 97 98 :=
  single ⟨97,by decide⟩ Raw.Case097.plan Raw.Case097.pivots
    (by decide +kernel) Raw.Case097.closed

theorem closed098 : Excluded 98 99 :=
  single ⟨98,by decide⟩ Raw.Case098.plan Raw.Case098.pivots
    (by decide +kernel) Raw.Case098.closed

theorem closed099 : Excluded 99 100 :=
  single ⟨99,by decide⟩ Raw.Case099.plan Raw.Case099.pivots
    (by decide +kernel) Raw.Case099.closed

theorem closed100 : Excluded 100 101 :=
  single ⟨100,by decide⟩ Raw.Case100.plan Raw.Case100.pivots
    (by decide +kernel) Raw.Case100.closed

theorem closed101 : Excluded 101 102 :=
  single ⟨101,by decide⟩ Raw.Case101.plan Raw.Case101.pivots
    (by decide +kernel) Raw.Case101.closed

theorem closed102 : Excluded 102 103 :=
  single ⟨102,by decide⟩ Raw.Case102.plan Raw.Case102.pivots
    (by decide +kernel) Raw.Case102.closed

theorem closed103 : Excluded 103 104 :=
  single ⟨103,by decide⟩ Raw.Case103.plan Raw.Case103.pivots
    (by decide +kernel) Raw.Case103.closed

theorem closed104 : Excluded 104 105 :=
  single ⟨104,by decide⟩ Raw.Case104.plan Raw.Case104.pivots
    (by decide +kernel) Raw.Case104.closed

theorem closed105 : Excluded 105 106 :=
  single ⟨105,by decide⟩ Raw.Case105.plan Raw.Case105.pivots
    (by decide +kernel) Raw.Case105.closed

theorem closed106 : Excluded 106 107 :=
  single ⟨106,by decide⟩ Raw.Case106.plan Raw.Case106.pivots
    (by decide +kernel) Raw.Case106.closed

theorem closed107 : Excluded 107 108 :=
  single ⟨107,by decide⟩ Raw.Case107.plan Raw.Case107.pivots
    (by decide +kernel) Raw.Case107.closed

theorem interval096 : Excluded 96 108 :=
  (Excluded.join
    (Excluded.join
    (Excluded.join
    (Excluded.join closed096 closed097)
    (Excluded.join closed098 closed099))
    (Excluded.join
    (Excluded.join closed100 closed101)
    (Excluded.join closed102 closed103)))
    (Excluded.join
    (Excluded.join closed104 closed105)
    (Excluded.join closed106 closed107)))

end RankCompetition.NR01.Gale.Sweep
