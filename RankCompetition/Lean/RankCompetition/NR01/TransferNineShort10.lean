module

public import RankCompetition.NR01.TransferNineShortSweep

/-! Verification for the shorter families at sign word 10.
The tree covers all sublists of length at least twelve. -/

@[expose] public section
set_option autoImplicit false
open Finset

namespace RankCompetition.NR01.Odd.Nine

namespace Short10
set_option maxHeartbeats 2800000

def find : List (List ℕ) := []

theorem done : Done 10 := by
  exact ⟨find,by decide +kernel⟩

end Short10

end RankCompetition.NR01.Odd.Nine
