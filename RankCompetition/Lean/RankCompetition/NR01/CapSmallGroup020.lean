module

public import RankCompetition.NR01.CapAccumulate
public import RankCompetition.NR01.CapSmallCase020
public import RankCompetition.NR01.CapSmallCase021
public import RankCompetition.NR01.CapSmallCase022
public import RankCompetition.NR01.CapSmallCase023
public import RankCompetition.NR01.CapSmallCase024
public import RankCompetition.NR01.CapSmallCase025
public import RankCompetition.NR01.CapSmallCase026
public import RankCompetition.NR01.CapSmallCase027
public import RankCompetition.NR01.CapSmallCase028
public import RankCompetition.NR01.CapSmallCase029

/-!
Kernel-checked local conflicts for both orders, rows 20 through 29.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

theorem gone020 : Gone 20 30 :=
  (Gone.join
    (Gone.join
    (Gone.join
    (Gone.join
    (Gone.of_checks check020_39 check020_40)
    (Gone.of_checks check021_39 check021_40))
    (Gone.join
    (Gone.of_checks check022_39 check022_40)
    (Gone.of_checks check023_39 check023_40)))
    (Gone.join
    (Gone.join
    (Gone.of_checks check024_39 check024_40)
    (Gone.of_checks check025_39 check025_40))
    (Gone.join
    (Gone.of_checks check026_39 check026_40)
    (Gone.of_checks check027_39 check027_40))))
    (Gone.join
    (Gone.of_checks check028_39 check028_40)
    (Gone.of_checks check029_39 check029_40)))

end RankCompetition.NR01.Odd.Ten.Verify
