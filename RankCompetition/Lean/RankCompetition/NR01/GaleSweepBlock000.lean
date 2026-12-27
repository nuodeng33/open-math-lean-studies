module

public import RankCompetition.NR01.GaleSweepInterval
public import RankCompetition.NR01.GaleSweepCase000
public import RankCompetition.NR01.GaleSweepCase001
public import RankCompetition.NR01.GaleSweepCase002
public import RankCompetition.NR01.GaleSweepCase003
public import RankCompetition.NR01.GaleSweepCase004
public import RankCompetition.NR01.GaleSweepCase005
public import RankCompetition.NR01.GaleSweepCase006
public import RankCompetition.NR01.GaleSweepCase007
public import RankCompetition.NR01.GaleSweepCase008
public import RankCompetition.NR01.GaleSweepCase009
public import RankCompetition.NR01.GaleSweepCase010
public import RankCompetition.NR01.GaleSweepCase011

/-!
Checked adjacency and terminal obstructions for the half-open roster interval [0, 12).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Sweep

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem closed000 : Excluded 0 1 :=
  single ⟨0,by decide⟩ Raw.Case000.plan Raw.Case000.pivots
    (by decide +kernel) Raw.Case000.closed

theorem closed001 : Excluded 1 2 :=
  single ⟨1,by decide⟩ Raw.Case001.plan Raw.Case001.pivots
    (by decide +kernel) Raw.Case001.closed

theorem closed002 : Excluded 2 3 :=
  single ⟨2,by decide⟩ Raw.Case002.plan Raw.Case002.pivots
    (by decide +kernel) Raw.Case002.closed

theorem closed003 : Excluded 3 4 :=
  single ⟨3,by decide⟩ Raw.Case003.plan Raw.Case003.pivots
    (by decide +kernel) Raw.Case003.closed

theorem closed004 : Excluded 4 5 :=
  single ⟨4,by decide⟩ Raw.Case004.plan Raw.Case004.pivots
    (by decide +kernel) Raw.Case004.closed

theorem closed005 : Excluded 5 6 :=
  single ⟨5,by decide⟩ Raw.Case005.plan Raw.Case005.pivots
    (by decide +kernel) Raw.Case005.closed

theorem closed006 : Excluded 6 7 :=
  single ⟨6,by decide⟩ Raw.Case006.plan Raw.Case006.pivots
    (by decide +kernel) Raw.Case006.closed

theorem closed007 : Excluded 7 8 :=
  single ⟨7,by decide⟩ Raw.Case007.plan Raw.Case007.pivots
    (by decide +kernel) Raw.Case007.closed

theorem closed008 : Excluded 8 9 :=
  single ⟨8,by decide⟩ Raw.Case008.plan Raw.Case008.pivots
    (by decide +kernel) Raw.Case008.closed

theorem closed009 : Excluded 9 10 :=
  single ⟨9,by decide⟩ Raw.Case009.plan Raw.Case009.pivots
    (by decide +kernel) Raw.Case009.closed

theorem closed010 : Excluded 10 11 :=
  single ⟨10,by decide⟩ Raw.Case010.plan Raw.Case010.pivots
    (by decide +kernel) Raw.Case010.closed

theorem closed011 : Excluded 11 12 :=
  single ⟨11,by decide⟩ Raw.Case011.plan Raw.Case011.pivots
    (by decide +kernel) Raw.Case011.closed

theorem interval000 : Excluded 0 12 :=
  (Excluded.join
    (Excluded.join
    (Excluded.join
    (Excluded.join closed000 closed001)
    (Excluded.join closed002 closed003))
    (Excluded.join
    (Excluded.join closed004 closed005)
    (Excluded.join closed006 closed007)))
    (Excluded.join
    (Excluded.join closed008 closed009)
    (Excluded.join closed010 closed011)))

end RankCompetition.NR01.Gale.Sweep
