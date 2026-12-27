module

public import RankCompetition.NR01.CapAccumulate
public import RankCompetition.NR01.CapSmallCase000
public import RankCompetition.NR01.CapSmallCase001
public import RankCompetition.NR01.CapSmallCase002
public import RankCompetition.NR01.CapSmallCase003
public import RankCompetition.NR01.CapSmallCase004
public import RankCompetition.NR01.CapSmallCase005
public import RankCompetition.NR01.CapSmallCase006
public import RankCompetition.NR01.CapSmallCase007
public import RankCompetition.NR01.CapSmallCase008
public import RankCompetition.NR01.CapSmallCase009

/-!
Kernel-checked local conflicts for both orders, rows 0 through 9.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

theorem gone000 : Gone 0 10 :=
  (Gone.join
    (Gone.join
    (Gone.join
    (Gone.join
    (Gone.of_checks check000_39 check000_40)
    (Gone.of_checks check001_39 check001_40))
    (Gone.join
    (Gone.of_checks check002_39 check002_40)
    (Gone.of_checks check003_39 check003_40)))
    (Gone.join
    (Gone.join
    (Gone.of_checks check004_39 check004_40)
    (Gone.of_checks check005_39 check005_40))
    (Gone.join
    (Gone.of_checks check006_39 check006_40)
    (Gone.of_checks check007_39 check007_40))))
    (Gone.join
    (Gone.of_checks check008_39 check008_40)
    (Gone.of_checks check009_39 check009_40)))

end RankCompetition.NR01.Odd.Ten.Verify
