module

public import RankCompetition.NR01.TransferTenInterval
public import RankCompetition.NR01.TransferTenSupport080
public import RankCompetition.NR01.TransferTenSupport081
public import RankCompetition.NR01.TransferTenSupport082
public import RankCompetition.NR01.TransferTenSupport083
public import RankCompetition.NR01.TransferTenSupport084
public import RankCompetition.NR01.TransferTenSupport085
public import RankCompetition.NR01.TransferTenSupport086
public import RankCompetition.NR01.TransferTenSupport087
public import RankCompetition.NR01.TransferTenSupport088
public import RankCompetition.NR01.TransferTenSupport089

/-! Certified support rows from 80 through 89. -/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Fast.Span080

theorem checked : Interval 80 90 :=
  (Interval.join (b := 85)
    (Interval.join (b := 82)
      (Interval.join (b := 81)
        (Interval.one Support080.checked)
        (Interval.one Support081.checked))
      (Interval.join (b := 83)
        (Interval.one Support082.checked)
        (Interval.join (b := 84)
          (Interval.one Support083.checked)
          (Interval.one Support084.checked))))
    (Interval.join (b := 87)
      (Interval.join (b := 86)
        (Interval.one Support085.checked)
        (Interval.one Support086.checked))
      (Interval.join (b := 88)
        (Interval.one Support087.checked)
        (Interval.join (b := 89)
          (Interval.one Support088.checked)
          (Interval.one Support089.checked)))))

end RankCompetition.NR01.Odd.Ten.Fast.Span080
