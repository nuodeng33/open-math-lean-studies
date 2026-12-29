module

public import RankCompetition.NR01.GaleSevenPack
public import RankCompetition.NR01.GaleEightMenu

/-!
Test all sign and tie patterns of seven labels, including repeated slopes.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Small

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

theorem chart7 : sweep 7 13 8 book7 hint7 0 64 = true := by decide +kernel

theorem complete7 : Complete 7 13 8 book7 hint7 := by
  intro s hs t ht
  exact sweep_at chart7 (Nat.zero_le _) hs ht

end RankCompetition.NR01.Gale.Small
