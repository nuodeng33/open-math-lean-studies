module

public import RankCompetition.NR01.GaleTenStore0
public import RankCompetition.NR01.GaleTenStore1
public import RankCompetition.NR01.GaleTenStore2
public import RankCompetition.NR01.GaleTenStore3
public import RankCompetition.NR01.GaleTenStore4
public import RankCompetition.NR01.GaleTenStore5
public import RankCompetition.NR01.GaleTenStore6
public import RankCompetition.NR01.GaleTenStore7
public import RankCompetition.NR01.GaleTenStore8
public import RankCompetition.NR01.GaleTenStore9
public import RankCompetition.NR01.GaleTenStore10
public import RankCompetition.NR01.GaleTenStore11
public import RankCompetition.NR01.GaleTenStore12
public import RankCompetition.NR01.GaleTenStore13
public import RankCompetition.NR01.GaleTenStore14
public import RankCompetition.NR01.GaleTenStore15
public import RankCompetition.NR01.GaleTenStore16
public import RankCompetition.NR01.GaleTenStore17
public import RankCompetition.NR01.GaleTenStore18

/-!
# Coverage of the residual list at order forty
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Forty.Check

theorem replayed : Certified 0 4827 :=
  (join (join (join (join bundle0 bundle1) (join bundle2 bundle3)) (join (join bundle4 bundle5) (join bundle6 (join bundle7 bundle8)))) (join (join (join bundle9 bundle10) (join bundle11 (join bundle12 bundle13))) (join (join bundle14 bundle15) (join bundle16 (join bundle17 bundle18)))))

end RankCompetition.NR01.Odd.Ten.Forty.Check
