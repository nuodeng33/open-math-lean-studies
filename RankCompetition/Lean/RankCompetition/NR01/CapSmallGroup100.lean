module

public import RankCompetition.NR01.CapAccumulate
public import RankCompetition.NR01.CapSmallCase100
public import RankCompetition.NR01.CapSmallCase101
public import RankCompetition.NR01.CapSmallCase102
public import RankCompetition.NR01.CapSmallCase103
public import RankCompetition.NR01.CapSmallCase104
public import RankCompetition.NR01.CapSmallCase105
public import RankCompetition.NR01.CapSmallCase106
public import RankCompetition.NR01.CapSmallCase107
public import RankCompetition.NR01.CapSmallCase108
public import RankCompetition.NR01.CapSmallCase109

/-!
Kernel-checked local conflicts for both orders, rows 100 through 109.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

theorem gone100 : Gone 100 110 :=
  (Gone.join
    (Gone.join
    (Gone.join
    (Gone.join
    (Gone.of_checks check100_39 check100_40)
    (Gone.of_checks check101_39 check101_40))
    (Gone.join
    (Gone.of_checks check102_39 check102_40)
    (Gone.of_checks check103_39 check103_40)))
    (Gone.join
    (Gone.join
    (Gone.of_checks check104_39 check104_40)
    (Gone.of_checks check105_39 check105_40))
    (Gone.join
    (Gone.of_checks check106_39 check106_40)
    (Gone.of_checks check107_39 check107_40))))
    (Gone.join
    (Gone.of_checks check108_39 check108_40)
    (Gone.of_checks check109_39 check109_40)))

end RankCompetition.NR01.Odd.Ten.Verify
