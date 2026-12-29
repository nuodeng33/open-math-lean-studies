module

public import RankCompetition.NR01.TransferTenInterval
public import RankCompetition.NR01.TransferTenSupport120
public import RankCompetition.NR01.TransferTenSupport121
public import RankCompetition.NR01.TransferTenSupport122
public import RankCompetition.NR01.TransferTenSupport123
public import RankCompetition.NR01.TransferTenSupport124
public import RankCompetition.NR01.TransferTenSupport125
public import RankCompetition.NR01.TransferTenSupport126
public import RankCompetition.NR01.TransferTenSupport127
public import RankCompetition.NR01.TransferTenSupport128
public import RankCompetition.NR01.TransferTenSupport129

/-! Certified support rows from 120 through 129. -/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Fast.Span120

theorem checked : Interval 120 130 :=
  (Interval.join (b := 125)
    (Interval.join (b := 122)
      (Interval.join (b := 121)
        (Interval.one Support120.checked)
        (Interval.one Support121.checked))
      (Interval.join (b := 123)
        (Interval.one Support122.checked)
        (Interval.join (b := 124)
          (Interval.one Support123.checked)
          (Interval.one Support124.checked))))
    (Interval.join (b := 127)
      (Interval.join (b := 126)
        (Interval.one Support125.checked)
        (Interval.one Support126.checked))
      (Interval.join (b := 128)
        (Interval.one Support127.checked)
        (Interval.join (b := 129)
          (Interval.one Support128.checked)
          (Interval.one Support129.checked)))))

end RankCompetition.NR01.Odd.Ten.Fast.Span120
