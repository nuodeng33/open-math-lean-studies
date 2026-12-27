module

public import RankCompetition.NR01.GaleClassCheck

/-!
# Verification for sign words 192 through 255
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
theorem rows_192 : sweep 192 16 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem rows_208 : sweep 208 16 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem rows_224 : sweep 224 16 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem rows_240 : sweep 240 16 = true := by decide +kernel


end Classify

end RankCompetition.NR01.Gale
