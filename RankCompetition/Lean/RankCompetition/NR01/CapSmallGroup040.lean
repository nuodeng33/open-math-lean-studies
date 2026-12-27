module

public import RankCompetition.NR01.CapAccumulate
public import RankCompetition.NR01.CapSmallCase040
public import RankCompetition.NR01.CapSmallCase041
public import RankCompetition.NR01.CapSmallCase042
public import RankCompetition.NR01.CapSmallCase043
public import RankCompetition.NR01.CapSmallCase044
public import RankCompetition.NR01.CapSmallCase045
public import RankCompetition.NR01.CapSmallCase046
public import RankCompetition.NR01.CapSmallCase047
public import RankCompetition.NR01.CapSmallCase048
public import RankCompetition.NR01.CapSmallCase049

/-!
Kernel-checked local conflicts for both orders, rows 40 through 49.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

theorem gone040 : Gone 40 50 :=
  (Gone.join
    (Gone.join
    (Gone.join
    (Gone.join
    (Gone.of_checks check040_39 check040_40)
    (Gone.of_checks check041_39 check041_40))
    (Gone.join
    (Gone.of_checks check042_39 check042_40)
    (Gone.of_checks check043_39 check043_40)))
    (Gone.join
    (Gone.join
    (Gone.of_checks check044_39 check044_40)
    (Gone.of_checks check045_39 check045_40))
    (Gone.join
    (Gone.of_checks check046_39 check046_40)
    (Gone.of_checks check047_39 check047_40))))
    (Gone.join
    (Gone.of_checks check048_39 check048_40)
    (Gone.of_checks check049_39 check049_40)))

end RankCompetition.NR01.Odd.Ten.Verify
