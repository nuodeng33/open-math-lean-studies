module

public import RankCompetition.NR01.GaleTenWide0
public import RankCompetition.NR01.GaleTenWide1
public import RankCompetition.NR01.GaleTenWide2
public import RankCompetition.NR01.GaleTenWide3

/-!
# Coverage of the enlarged list at order forty
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Forty.Wide

theorem replayed : Certified 0 5576 :=
  (join (join bundle0 bundle1) (join bundle2 bundle3))

end RankCompetition.NR01.Odd.Ten.Forty.Wide
