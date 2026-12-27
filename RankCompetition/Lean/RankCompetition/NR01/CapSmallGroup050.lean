module

public import RankCompetition.NR01.CapAccumulate
public import RankCompetition.NR01.CapSmallCase050
public import RankCompetition.NR01.CapSmallCase051
public import RankCompetition.NR01.CapSmallCase052
public import RankCompetition.NR01.CapSmallCase053
public import RankCompetition.NR01.CapSmallCase054
public import RankCompetition.NR01.CapSmallCase055
public import RankCompetition.NR01.CapSmallCase056
public import RankCompetition.NR01.CapSmallCase057
public import RankCompetition.NR01.CapSmallCase058
public import RankCompetition.NR01.CapSmallCase059

/-!
Kernel-checked local conflicts for both orders, rows 50 through 59.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

theorem gone050 : Gone 50 60 :=
  (Gone.join
    (Gone.join
    (Gone.join
    (Gone.join
    (Gone.of_checks check050_39 check050_40)
    (Gone.of_checks check051_39 check051_40))
    (Gone.join
    (Gone.of_checks check052_39 check052_40)
    (Gone.of_checks check053_39 check053_40)))
    (Gone.join
    (Gone.join
    (Gone.of_checks check054_39 check054_40)
    (Gone.of_checks check055_39 check055_40))
    (Gone.join
    (Gone.of_checks check056_39 check056_40)
    (Gone.of_checks check057_39 check057_40))))
    (Gone.join
    (Gone.of_checks check058_39 check058_40)
    (Gone.of_checks check059_39 check059_40)))

end RankCompetition.NR01.Odd.Ten.Verify
