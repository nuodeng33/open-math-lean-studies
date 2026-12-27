module

public import RankCompetition.NR01.GaleClassCheck

/-!
# Verification for sign words 64 through 127
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale

namespace Classify

open Bits

set_option maxHeartbeats 4000000 in
theorem rows_64 : sweep 64 16 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem rows_80 : sweep 80 16 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem rows_96 : sweep 96 16 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem rows_112 : sweep 112 16 = true := by decide +kernel


end Classify

end RankCompetition.NR01.Gale
