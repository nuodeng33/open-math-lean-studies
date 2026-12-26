module

public import RankCompetition.TR05.BandCases

/-!
Testing high orders by sorted multisets of mode sizes.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence.Band

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Chart
variable {K Q : Type}

open RankCompetition.TR05.Group.Block
namespace Search
variable {d a k t : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)} {l : List ℕ}

open RankCompetition.TR05.Radix

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem checked8 : supported 5 ([] : Table 8) = true := by decide +kernel

end Search

end RankCompetition.TR05.Confluence.Band
