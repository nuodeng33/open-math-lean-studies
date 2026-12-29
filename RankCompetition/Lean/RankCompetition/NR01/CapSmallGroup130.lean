module

public import RankCompetition.NR01.CapAccumulate
public import RankCompetition.NR01.CapSmallCase130
public import RankCompetition.NR01.CapSmallCase131
public import RankCompetition.NR01.CapSmallCase132
public import RankCompetition.NR01.CapSmallCase133
public import RankCompetition.NR01.CapSmallCase134
public import RankCompetition.NR01.CapSmallCase135
public import RankCompetition.NR01.CapSmallCase136
public import RankCompetition.NR01.CapSmallCase137
public import RankCompetition.NR01.CapSmallCase138

/-!
Kernel-checked local conflicts for both orders, rows 130 through 138.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

theorem gone130 : Gone 130 139 :=
  (Gone.join
    (Gone.join
    (Gone.join
    (Gone.join
    (Gone.of_checks check130_39 check130_40)
    (Gone.of_checks check131_39 check131_40))
    (Gone.join
    (Gone.of_checks check132_39 check132_40)
    (Gone.of_checks check133_39 check133_40)))
    (Gone.join
    (Gone.join
    (Gone.of_checks check134_39 check134_40)
    (Gone.of_checks check135_39 check135_40))
    (Gone.join
    (Gone.of_checks check136_39 check136_40)
    (Gone.of_checks check137_39 check137_40))))
    (Gone.of_checks check138_39 check138_40))

end RankCompetition.NR01.Odd.Ten.Verify
