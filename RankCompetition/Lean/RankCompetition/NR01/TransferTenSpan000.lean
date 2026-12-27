module

public import RankCompetition.NR01.TransferTenInterval
public import RankCompetition.NR01.TransferTenSupport000
public import RankCompetition.NR01.TransferTenSupport001
public import RankCompetition.NR01.TransferTenSupport002
public import RankCompetition.NR01.TransferTenSupport003
public import RankCompetition.NR01.TransferTenSupport004
public import RankCompetition.NR01.TransferTenSupport005
public import RankCompetition.NR01.TransferTenSupport006
public import RankCompetition.NR01.TransferTenSupport007
public import RankCompetition.NR01.TransferTenSupport008
public import RankCompetition.NR01.TransferTenSupport009

/-! Certified support rows from 0 through 9. -/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Fast.Span000

theorem checked : Interval 0 10 :=
  (Interval.join (b := 5)
    (Interval.join (b := 2)
      (Interval.join (b := 1)
        (Interval.one Support000.checked)
        (Interval.one Support001.checked))
      (Interval.join (b := 3)
        (Interval.one Support002.checked)
        (Interval.join (b := 4)
          (Interval.one Support003.checked)
          (Interval.one Support004.checked))))
    (Interval.join (b := 7)
      (Interval.join (b := 6)
        (Interval.one Support005.checked)
        (Interval.one Support006.checked))
      (Interval.join (b := 8)
        (Interval.one Support007.checked)
        (Interval.join (b := 9)
          (Interval.one Support008.checked)
          (Interval.one Support009.checked)))))

end RankCompetition.NR01.Odd.Ten.Fast.Span000
