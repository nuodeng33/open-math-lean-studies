module

public import RankCompetition.NR01.GaleSweepInterval
public import RankCompetition.NR01.GaleSweepCase168
public import RankCompetition.NR01.GaleSweepCase169
public import RankCompetition.NR01.GaleSweepCase170
public import RankCompetition.NR01.GaleSweepCase171
public import RankCompetition.NR01.GaleSweepCase172
public import RankCompetition.NR01.GaleSweepCase173
public import RankCompetition.NR01.GaleSweepCase174
public import RankCompetition.NR01.GaleSweepCase175
public import RankCompetition.NR01.GaleSweepCase176
public import RankCompetition.NR01.GaleSweepCase177
public import RankCompetition.NR01.GaleSweepCase178
public import RankCompetition.NR01.GaleSweepCase179

/-!
Checked adjacency and terminal obstructions for the half-open roster interval [168, 180).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Sweep

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem closed168 : Excluded 168 169 :=
  single ⟨168,by decide⟩ Raw.Case168.plan Raw.Case168.pivots
    (by decide +kernel) Raw.Case168.closed

theorem closed169 : Excluded 169 170 :=
  single ⟨169,by decide⟩ Raw.Case169.plan Raw.Case169.pivots
    (by decide +kernel) Raw.Case169.closed

theorem closed170 : Excluded 170 171 :=
  single ⟨170,by decide⟩ Raw.Case170.plan Raw.Case170.pivots
    (by decide +kernel) Raw.Case170.closed

theorem closed171 : Excluded 171 172 :=
  single ⟨171,by decide⟩ Raw.Case171.plan Raw.Case171.pivots
    (by decide +kernel) Raw.Case171.closed

theorem closed172 : Excluded 172 173 :=
  single ⟨172,by decide⟩ Raw.Case172.plan Raw.Case172.pivots
    (by decide +kernel) Raw.Case172.closed

theorem closed173 : Excluded 173 174 :=
  single ⟨173,by decide⟩ Raw.Case173.plan Raw.Case173.pivots
    (by decide +kernel) Raw.Case173.closed

theorem closed174 : Excluded 174 175 :=
  single ⟨174,by decide⟩ Raw.Case174.plan Raw.Case174.pivots
    (by decide +kernel) Raw.Case174.closed

theorem closed175 : Excluded 175 176 :=
  single ⟨175,by decide⟩ Raw.Case175.plan Raw.Case175.pivots
    (by decide +kernel) Raw.Case175.closed

theorem closed176 : Excluded 176 177 :=
  single ⟨176,by decide⟩ Raw.Case176.plan Raw.Case176.pivots
    (by decide +kernel) Raw.Case176.closed

theorem closed177 : Excluded 177 178 :=
  single ⟨177,by decide⟩ Raw.Case177.plan Raw.Case177.pivots
    (by decide +kernel) Raw.Case177.closed

theorem closed178 : Excluded 178 179 :=
  single ⟨178,by decide⟩ Raw.Case178.plan Raw.Case178.pivots
    (by decide +kernel) Raw.Case178.closed

theorem closed179 : Excluded 179 180 :=
  single ⟨179,by decide⟩ Raw.Case179.plan Raw.Case179.pivots
    (by decide +kernel) Raw.Case179.closed

theorem interval168 : Excluded 168 180 :=
  (Excluded.join
    (Excluded.join
    (Excluded.join
    (Excluded.join closed168 closed169)
    (Excluded.join closed170 closed171))
    (Excluded.join
    (Excluded.join closed172 closed173)
    (Excluded.join closed174 closed175)))
    (Excluded.join
    (Excluded.join closed176 closed177)
    (Excluded.join closed178 closed179)))

end RankCompetition.NR01.Gale.Sweep
