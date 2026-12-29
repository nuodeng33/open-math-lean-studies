module

public import RankCompetition.TR05.JetEdgeTree

/-!
First finite check of the middle sizes.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Edge

set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
theorem segment2 : Verified 2 12 := tested (lo:=2) (n:=10) (by decide +kernel)

end RankCompetition.TR05.Jet.Edge
