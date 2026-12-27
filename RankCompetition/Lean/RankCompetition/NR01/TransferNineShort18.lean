module

public import RankCompetition.NR01.TransferNineShortSweep

/-! Verification for the shorter families at sign word 18.
The tree covers all sublists of length at least twelve. -/

@[expose] public section
set_option autoImplicit false
open Finset

namespace RankCompetition.NR01.Odd.Nine

namespace Short18
set_option maxHeartbeats 2800000

def find : List (List ℕ) := []

theorem done : Done 18 := by
  exact ⟨find,by decide +kernel⟩

end Short18

end RankCompetition.NR01.Odd.Nine
