module

public import RankCompetition.NR01.GaleClassCheck

/-!
# Verification for sign words 0 through 63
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
theorem rows_0 : sweep 0 16 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem rows_16 : sweep 16 16 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem rows_32 : sweep 32 16 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem rows_48 : sweep 48 16 = true := by decide +kernel


end Classify

end RankCompetition.NR01.Gale
