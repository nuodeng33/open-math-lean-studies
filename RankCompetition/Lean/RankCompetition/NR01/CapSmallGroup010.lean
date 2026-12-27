module

public import RankCompetition.NR01.CapAccumulate
public import RankCompetition.NR01.CapSmallCase010
public import RankCompetition.NR01.CapSmallCase011
public import RankCompetition.NR01.CapSmallCase012
public import RankCompetition.NR01.CapSmallCase013
public import RankCompetition.NR01.CapSmallCase014
public import RankCompetition.NR01.CapSmallCase015
public import RankCompetition.NR01.CapSmallCase016
public import RankCompetition.NR01.CapSmallCase017
public import RankCompetition.NR01.CapSmallCase018
public import RankCompetition.NR01.CapSmallCase019

/-!
Kernel-checked local conflicts for both orders, rows 10 through 19.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

theorem gone010 : Gone 10 20 :=
  (Gone.join
    (Gone.join
    (Gone.join
    (Gone.join
    (Gone.of_checks check010_39 check010_40)
    (Gone.of_checks check011_39 check011_40))
    (Gone.join
    (Gone.of_checks check012_39 check012_40)
    (Gone.of_checks check013_39 check013_40)))
    (Gone.join
    (Gone.join
    (Gone.of_checks check014_39 check014_40)
    (Gone.of_checks check015_39 check015_40))
    (Gone.join
    (Gone.of_checks check016_39 check016_40)
    (Gone.of_checks check017_39 check017_40))))
    (Gone.join
    (Gone.of_checks check018_39 check018_40)
    (Gone.of_checks check019_39 check019_40)))

end RankCompetition.NR01.Odd.Ten.Verify
