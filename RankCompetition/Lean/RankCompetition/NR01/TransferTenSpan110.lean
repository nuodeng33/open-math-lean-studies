module

public import RankCompetition.NR01.TransferTenInterval
public import RankCompetition.NR01.TransferTenSupport110
public import RankCompetition.NR01.TransferTenSupport111
public import RankCompetition.NR01.TransferTenSupport112
public import RankCompetition.NR01.TransferTenSupport113
public import RankCompetition.NR01.TransferTenSupport114
public import RankCompetition.NR01.TransferTenSupport115
public import RankCompetition.NR01.TransferTenSupport116
public import RankCompetition.NR01.TransferTenSupport117
public import RankCompetition.NR01.TransferTenSupport118
public import RankCompetition.NR01.TransferTenSupport119

/-! Certified support rows from 110 through 119. -/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Fast.Span110

theorem checked : Interval 110 120 :=
  (Interval.join (b := 115)
    (Interval.join (b := 112)
      (Interval.join (b := 111)
        (Interval.one Support110.checked)
        (Interval.one Support111.checked))
      (Interval.join (b := 113)
        (Interval.one Support112.checked)
        (Interval.join (b := 114)
          (Interval.one Support113.checked)
          (Interval.one Support114.checked))))
    (Interval.join (b := 117)
      (Interval.join (b := 116)
        (Interval.one Support115.checked)
        (Interval.one Support116.checked))
      (Interval.join (b := 118)
        (Interval.one Support117.checked)
        (Interval.join (b := 119)
          (Interval.one Support118.checked)
          (Interval.one Support119.checked)))))

end RankCompetition.NR01.Odd.Ten.Fast.Span110
