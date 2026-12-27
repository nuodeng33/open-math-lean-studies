module

public import RankCompetition.NR01.GaleTenSingle0
public import RankCompetition.NR01.GaleTenSingle1
public import RankCompetition.NR01.GaleTenSingle2
public import RankCompetition.NR01.GaleTenSingle3
public import RankCompetition.NR01.GaleTenSingle4
public import RankCompetition.NR01.GaleTenSingle5
public import RankCompetition.NR01.GaleTenSingle6
public import RankCompetition.NR01.GaleTenSingle7
public import RankCompetition.NR01.GaleTenSingle8
public import RankCompetition.NR01.GaleTenSingle9

/-!
# Coverage of the residual list at order thirty-nine
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.ThirtyNine

theorem replayed : Certified 0 7247 :=
  (join (join (join bundle0 bundle1) (join bundle2 (join bundle3 bundle4))) (join (join bundle5 bundle6) (join bundle7 (join bundle8 bundle9))))

end RankCompetition.NR01.Odd.Ten.ThirtyNine
