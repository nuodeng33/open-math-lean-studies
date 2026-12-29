module

public import RankCompetition.TR05.JetTriangleLiftPage3
public import RankCompetition.TR05.JetTriangleLiftPage12
public import RankCompetition.TR05.JetTriangleLiftPage14
public import RankCompetition.TR05.JetTriangleLiftPage15
public import RankCompetition.TR05.JetTriangleLiftPage16
public import RankCompetition.TR05.JetTriangleLiftPage17
public import RankCompetition.TR05.JetTriangleLiftPage18
public import RankCompetition.TR05.JetTriangleLiftPage19
public import RankCompetition.TR05.JetTriangleLiftPage20
public import RankCompetition.TR05.JetTriangleLiftPage21
public import RankCompetition.TR05.JetTriangleLiftPage22
public import RankCompetition.TR05.JetTriangleLiftPage24
public import RankCompetition.TR05.JetTriangleLiftPage29
public import RankCompetition.TR05.JetTriangleLiftPage37
public import RankCompetition.TR05.JetTriangleLiftPage46
public import RankCompetition.TR05.JetTriangleLiftPage55
public import RankCompetition.TR05.JetTriangleLiftPage64
public import RankCompetition.TR05.JetTriangleLiftPage74
public import RankCompetition.TR05.JetTriangleLiftPage84

/-!
Middle dimensions three through 95.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RankCompetition.TR05.Jet.Triangle.Lift

theorem tested : covers 3 96 :=
    (join (join (join (join panel3
    panel12)
    (join panel14
    panel15))
    (join (join panel16
    panel17)
    (join panel18
    (join panel19
    panel20))))
    (join (join (join panel21
    panel22)
    (join panel24
    (join panel29
    panel37)))
    (join (join panel46
    panel55)
    (join panel64
    (join panel74
    panel84)))))

end RankCompetition.TR05.Jet.Triangle.Lift
