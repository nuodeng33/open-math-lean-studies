module

public import RankCompetition.TR05.JetTriangleRange2
public import RankCompetition.TR05.JetTriangleRange10
public import RankCompetition.TR05.JetTriangleRange12
public import RankCompetition.TR05.JetTriangleRange13
public import RankCompetition.TR05.JetTriangleRange14
public import RankCompetition.TR05.JetTriangleRange15
public import RankCompetition.TR05.JetTriangleRange16
public import RankCompetition.TR05.JetTriangleRange17
public import RankCompetition.TR05.JetTriangleRange18
public import RankCompetition.TR05.JetTriangleRange19
public import RankCompetition.TR05.JetTriangleRange20
public import RankCompetition.TR05.JetTriangleRange21
public import RankCompetition.TR05.JetTriangleRange22
public import RankCompetition.TR05.JetTriangleRange23
public import RankCompetition.TR05.JetTriangleRange24
public import RankCompetition.TR05.JetTriangleRange25
public import RankCompetition.TR05.JetTriangleRange26
public import RankCompetition.TR05.JetTriangleRange27
public import RankCompetition.TR05.JetTriangleRange29
public import RankCompetition.TR05.JetTriangleRange32
public import RankCompetition.TR05.JetTriangleRange37
public import RankCompetition.TR05.JetTriangleRange43
public import RankCompetition.TR05.JetTriangleRange50
public import RankCompetition.TR05.JetTriangleRange58
public import RankCompetition.TR05.JetTriangleRange66
public import RankCompetition.TR05.JetTriangleRange74
public import RankCompetition.TR05.JetTriangleRange83
public import RankCompetition.TR05.JetTriangleRange92
public import RankCompetition.TR05.JetTriangleRange101
public import RankCompetition.TR05.JetTriangleRange110
public import RankCompetition.TR05.JetTriangleRange120
public import RankCompetition.TR05.JetTriangleRange130
public import RankCompetition.TR05.JetTriangleRange140
public import RankCompetition.TR05.JetTriangleRange150
public import RankCompetition.TR05.JetTriangleRange160
public import RankCompetition.TR05.JetTriangleRange170
public import RankCompetition.TR05.JetTriangleRange180
public import RankCompetition.TR05.JetTriangleRange190
public import RankCompetition.TR05.JetTriangleRange200
public import RankCompetition.TR05.JetTriangleRange210
public import RankCompetition.TR05.JetTriangleRange220
public import RankCompetition.TR05.JetTriangleRange230

/-!
Assemble the closed integer intervals at quotients two through 239.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RankCompetition.TR05.Jet.Triangle

theorem checked : Covered 2 240 :=
    (Covered.join (Covered.join (Covered.join (Covered.join (Covered.join range2
    range10)
    (Covered.join range12
    (Covered.join range13
    range14)))
    (Covered.join (Covered.join range15
    range16)
    (Covered.join range17
    (Covered.join range18
    range19))))
    (Covered.join (Covered.join (Covered.join range20
    range21)
    (Covered.join range22
    (Covered.join range23
    range24)))
    (Covered.join (Covered.join range25
    (Covered.join range26
    range27))
    (Covered.join range29
    (Covered.join range32
    range37)))))
    (Covered.join (Covered.join (Covered.join (Covered.join range43
    range50)
    (Covered.join range58
    (Covered.join range66
    range74)))
    (Covered.join (Covered.join range83
    range92)
    (Covered.join range101
    (Covered.join range110
    range120))))
    (Covered.join (Covered.join (Covered.join range130
    range140)
    (Covered.join range150
    (Covered.join range160
    range170)))
    (Covered.join (Covered.join range180
    (Covered.join range190
    range200))
    (Covered.join range210
    (Covered.join range220
    range230))))))

end RankCompetition.TR05.Jet.Triangle
