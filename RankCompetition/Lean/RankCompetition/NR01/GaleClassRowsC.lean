module

public import RankCompetition.NR01.GaleClassCheck

/-!
# Verification for sign words 128 through 191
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
theorem rows_128 : sweep 128 16 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem rows_144 : sweep 144 16 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem rows_160 : sweep 160 16 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem rows_176 : sweep 176 16 = true := by decide +kernel


end Classify

end RankCompetition.NR01.Gale
