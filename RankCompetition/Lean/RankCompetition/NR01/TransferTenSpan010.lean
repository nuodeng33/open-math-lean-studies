module

public import RankCompetition.NR01.TransferTenInterval
public import RankCompetition.NR01.TransferTenSupport010
public import RankCompetition.NR01.TransferTenSupport011
public import RankCompetition.NR01.TransferTenSupport012
public import RankCompetition.NR01.TransferTenSupport013
public import RankCompetition.NR01.TransferTenSupport014
public import RankCompetition.NR01.TransferTenSupport015
public import RankCompetition.NR01.TransferTenSupport016
public import RankCompetition.NR01.TransferTenSupport017
public import RankCompetition.NR01.TransferTenSupport018
public import RankCompetition.NR01.TransferTenSupport019

/-! Certified support rows from 10 through 19. -/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Fast.Span010

theorem checked : Interval 10 20 :=
  (Interval.join (b := 15)
    (Interval.join (b := 12)
      (Interval.join (b := 11)
        (Interval.one Support010.checked)
        (Interval.one Support011.checked))
      (Interval.join (b := 13)
        (Interval.one Support012.checked)
        (Interval.join (b := 14)
          (Interval.one Support013.checked)
          (Interval.one Support014.checked))))
    (Interval.join (b := 17)
      (Interval.join (b := 16)
        (Interval.one Support015.checked)
        (Interval.one Support016.checked))
      (Interval.join (b := 18)
        (Interval.one Support017.checked)
        (Interval.join (b := 19)
          (Interval.one Support018.checked)
          (Interval.one Support019.checked)))))

end RankCompetition.NR01.Odd.Ten.Fast.Span010
