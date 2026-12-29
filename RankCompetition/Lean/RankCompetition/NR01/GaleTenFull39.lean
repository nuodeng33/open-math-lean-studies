module

public import RankCompetition.NR01.GaleTenLPAll

/-!
# All candidate rosters for the three-hidden-face test
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Verify.Triples

theorem all_completed (i : ℕ) (hi : i < 139) : Completed i :=
  all_cases i (Nat.zero_le _) hi

end RankCompetition.NR01.Odd.Ten.Verify.Triples
