module

public import RankCompetition.TR05.JetEdgeTest2
public import RankCompetition.TR05.JetEdgeTest12
public import RankCompetition.TR05.JetEdgeTest28
public import RankCompetition.TR05.JetEdgeTest44
public import RankCompetition.TR05.JetEdgeTest60
public import RankCompetition.TR05.JetEdgeTest76
public import RankCompetition.TR05.JetEdgeTest92

/-!
The initial range for the two smaller sides.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Edge

theorem table : Verified 2 96 :=
  ((segment2.join segment12).join (segment28.join segment44)).join
    ((segment60.join segment76).join segment92)

end RankCompetition.TR05.Jet.Edge
