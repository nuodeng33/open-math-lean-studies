module

public import RankCompetition.TR05.CubeResolve
public import RankCompetition.TR05.CubeChecks

/-!
The largest allowed binary rank at each order from seven to thirteen.
The integer checks include the allocation of the polar columns.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Binary

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Growth
variable {d k j : ℕ}

set_option maxHeartbeats 3500000
set_option maxRecDepth 6000

theorem top_7 : Solves 7 14 := by
  exact certify (k:=0) (A:=fun i => 1 + 3*2^(3+2*i.val))
    ⟨0,by decide⟩ ⟨1,by decide⟩ ⟨2,by decide⟩ (j:=14) (l:=spares 7 0)
    blocked_7.2 (by decide +kernel) blocked_7.1

theorem top_8 : Solves 8 26 := by
  exact certify (k:=0) (A:=fun i => 1 + 3*2^(3+2*i.val))
    ⟨0,by decide⟩ ⟨1,by decide⟩ ⟨2,by decide⟩ (j:=26) (l:=spares 8 0)
    blocked_8.2 (by decide +kernel) blocked_8.1

theorem top_9 : Solves 9 49 := by
  exact certify (k:=1) (A:=fun i => 1 + 3*2^(3+2*i.val))
    ⟨0,by decide⟩ ⟨1,by decide⟩ ⟨2,by decide⟩ (j:=48) (l:=spares 9 1)
    blocked_9.2 (by decide +kernel) blocked_9.1

theorem top_10 : Solves 10 91 := by
  exact certify (k:=2) (A:=fun i => 1 + 3*2^(3+2*i.val))
    ⟨0,by decide⟩ ⟨1,by decide⟩ ⟨2,by decide⟩ (j:=89) (l:=spares 10 2)
    blocked_10.2 (by decide +kernel) blocked_10.1

theorem top_11 : Solves 11 168 := by
  exact certify (k:=0) (A:=fun i => 1 + 3*2^(3+2*i.val))
    ⟨0,by decide⟩ ⟨1,by decide⟩ ⟨2,by decide⟩ (j:=168) (l:=spares 11 0)
    blocked_11.2 (by decide +kernel) blocked_11.1

theorem top_12 : Solves 12 313 := by
  exact certify (k:=2) (A:=fun i => 1 + 3*2^(3+2*i.val))
    ⟨0,by decide⟩ ⟨1,by decide⟩ ⟨2,by decide⟩ (j:=311) (l:=spares 12 2)
    blocked_12.2 (by decide +kernel) blocked_12.1

theorem top_13 : Solves 13 583 := by
  exact certify (k:=2) (A:=fun i => 1 + 3*2^(3+2*i.val))
    ⟨0,by decide⟩ ⟨1,by decide⟩ ⟨2,by decide⟩ (j:=581) (l:=spares 13 2)
    blocked_13.2 (by decide +kernel) blocked_13.1

theorem top (h : 7 ≤ d) (hle : d ≤ 13) :
    Solves d (2^d / (d+1) - 2) := by
  interval_cases d
  · exact top_7
  · exact top_8
  · exact top_9
  · exact top_10
  · exact top_11
  · exact top_12
  · exact top_13

end RankCompetition.TR05.Binary
