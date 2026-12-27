module

public import RankCompetition.NR01.TransferTenInterval
public import RankCompetition.NR01.TransferTenSupport030
public import RankCompetition.NR01.TransferTenSupport031
public import RankCompetition.NR01.TransferTenSupport032
public import RankCompetition.NR01.TransferTenSupport033
public import RankCompetition.NR01.TransferTenSupport034
public import RankCompetition.NR01.TransferTenSupport035
public import RankCompetition.NR01.TransferTenSupport036
public import RankCompetition.NR01.TransferTenSupport037
public import RankCompetition.NR01.TransferTenSupport038
public import RankCompetition.NR01.TransferTenSupport039

/-! Certified support rows from 30 through 39. -/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Fast.Span030

theorem checked : Interval 30 40 :=
  (Interval.join (b := 35)
    (Interval.join (b := 32)
      (Interval.join (b := 31)
        (Interval.one Support030.checked)
        (Interval.one Support031.checked))
      (Interval.join (b := 33)
        (Interval.one Support032.checked)
        (Interval.join (b := 34)
          (Interval.one Support033.checked)
          (Interval.one Support034.checked))))
    (Interval.join (b := 37)
      (Interval.join (b := 36)
        (Interval.one Support035.checked)
        (Interval.one Support036.checked))
      (Interval.join (b := 38)
        (Interval.one Support037.checked)
        (Interval.join (b := 39)
          (Interval.one Support038.checked)
          (Interval.one Support039.checked)))))

end RankCompetition.NR01.Odd.Ten.Fast.Span030
