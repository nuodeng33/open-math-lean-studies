module

public import RankCompetition.NR01.GaleSweepInterval
public import RankCompetition.NR01.GaleSweepCase012
public import RankCompetition.NR01.GaleSweepCase013
public import RankCompetition.NR01.GaleSweepCase014
public import RankCompetition.NR01.GaleSweepCase015
public import RankCompetition.NR01.GaleSweepCase016
public import RankCompetition.NR01.GaleSweepCase017
public import RankCompetition.NR01.GaleSweepCase018
public import RankCompetition.NR01.GaleSweepCase019
public import RankCompetition.NR01.GaleSweepCase020
public import RankCompetition.NR01.GaleSweepCase021
public import RankCompetition.NR01.GaleSweepCase022
public import RankCompetition.NR01.GaleSweepCase023

/-!
Checked adjacency and terminal obstructions for the half-open roster interval [12, 24).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Sweep

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem closed012 : Excluded 12 13 :=
  single ⟨12,by decide⟩ Raw.Case012.plan Raw.Case012.pivots
    (by decide +kernel) Raw.Case012.closed

theorem closed013 : Excluded 13 14 :=
  single ⟨13,by decide⟩ Raw.Case013.plan Raw.Case013.pivots
    (by decide +kernel) Raw.Case013.closed

theorem closed014 : Excluded 14 15 :=
  single ⟨14,by decide⟩ Raw.Case014.plan Raw.Case014.pivots
    (by decide +kernel) Raw.Case014.closed

theorem closed015 : Excluded 15 16 :=
  single ⟨15,by decide⟩ Raw.Case015.plan Raw.Case015.pivots
    (by decide +kernel) Raw.Case015.closed

theorem closed016 : Excluded 16 17 :=
  single ⟨16,by decide⟩ Raw.Case016.plan Raw.Case016.pivots
    (by decide +kernel) Raw.Case016.closed

theorem closed017 : Excluded 17 18 :=
  single ⟨17,by decide⟩ Raw.Case017.plan Raw.Case017.pivots
    (by decide +kernel) Raw.Case017.closed

theorem closed018 : Excluded 18 19 :=
  single ⟨18,by decide⟩ Raw.Case018.plan Raw.Case018.pivots
    (by decide +kernel) Raw.Case018.closed

theorem closed019 : Excluded 19 20 :=
  single ⟨19,by decide⟩ Raw.Case019.plan Raw.Case019.pivots
    (by decide +kernel) Raw.Case019.closed

theorem closed020 : Excluded 20 21 :=
  single ⟨20,by decide⟩ Raw.Case020.plan Raw.Case020.pivots
    (by decide +kernel) Raw.Case020.closed

theorem closed021 : Excluded 21 22 :=
  single ⟨21,by decide⟩ Raw.Case021.plan Raw.Case021.pivots
    (by decide +kernel) Raw.Case021.closed

theorem closed022 : Excluded 22 23 :=
  single ⟨22,by decide⟩ Raw.Case022.plan Raw.Case022.pivots
    (by decide +kernel) Raw.Case022.closed

theorem closed023 : Excluded 23 24 :=
  single ⟨23,by decide⟩ Raw.Case023.plan Raw.Case023.pivots
    (by decide +kernel) Raw.Case023.closed

theorem interval012 : Excluded 12 24 :=
  (Excluded.join
    (Excluded.join
    (Excluded.join
    (Excluded.join closed012 closed013)
    (Excluded.join closed014 closed015))
    (Excluded.join
    (Excluded.join closed016 closed017)
    (Excluded.join closed018 closed019)))
    (Excluded.join
    (Excluded.join closed020 closed021)
    (Excluded.join closed022 closed023)))

end RankCompetition.NR01.Gale.Sweep
