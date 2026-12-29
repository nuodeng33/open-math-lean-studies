module

public import RankCompetition.TR05.JetTwinPart5
public import RankCompetition.TR05.JetTwinPart15
public import RankCompetition.TR05.JetTwinPart22
public import RankCompetition.TR05.JetTwinPart29
public import RankCompetition.TR05.JetTwinPart36
public import RankCompetition.TR05.JetTwinPart42
public import RankCompetition.TR05.JetTwinPart47
public import RankCompetition.TR05.JetTwinPart52
public import RankCompetition.TR05.JetTwinPart56
public import RankCompetition.TR05.JetTwinPart60

/-!
Complete branching certificate for largest dimensions below 64 and short third dimensions.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Twin

open Circuit Circuit.EqualRows
variable {a b c p q s r m n t : ℕ}

namespace Test
theorem checked : good 5 64 :=
  join part5 (
    join part15 (
    join part22 (
    join part29 (
    join part36 (
    join part42 (
    join part47 (
    join part52 (
    join part56 (part60)))))))))
end Test

end RankCompetition.TR05.Jet.Twin
