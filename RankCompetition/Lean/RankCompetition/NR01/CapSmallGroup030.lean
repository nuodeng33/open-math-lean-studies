module

public import RankCompetition.NR01.CapAccumulate
public import RankCompetition.NR01.CapSmallCase030
public import RankCompetition.NR01.CapSmallCase031
public import RankCompetition.NR01.CapSmallCase032
public import RankCompetition.NR01.CapSmallCase033
public import RankCompetition.NR01.CapSmallCase034
public import RankCompetition.NR01.CapSmallCase035
public import RankCompetition.NR01.CapSmallCase036
public import RankCompetition.NR01.CapSmallCase037
public import RankCompetition.NR01.CapSmallCase038
public import RankCompetition.NR01.CapSmallCase039

/-!
Kernel-checked local conflicts for both orders, rows 30 through 39.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

theorem gone030 : Gone 30 40 :=
  (Gone.join
    (Gone.join
    (Gone.join
    (Gone.join
    (Gone.of_checks check030_39 check030_40)
    (Gone.of_checks check031_39 check031_40))
    (Gone.join
    (Gone.of_checks check032_39 check032_40)
    (Gone.of_checks check033_39 check033_40)))
    (Gone.join
    (Gone.join
    (Gone.of_checks check034_39 check034_40)
    (Gone.of_checks check035_39 check035_40))
    (Gone.join
    (Gone.of_checks check036_39 check036_40)
    (Gone.of_checks check037_39 check037_40))))
    (Gone.join
    (Gone.of_checks check038_39 check038_40)
    (Gone.of_checks check039_39 check039_40)))

end RankCompetition.NR01.Odd.Ten.Verify
