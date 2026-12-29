module

public import RankCompetition.NR01.TransferTenInterval
public import RankCompetition.NR01.TransferTenSupport060
public import RankCompetition.NR01.TransferTenSupport061
public import RankCompetition.NR01.TransferTenSupport062
public import RankCompetition.NR01.TransferTenSupport063
public import RankCompetition.NR01.TransferTenSupport064
public import RankCompetition.NR01.TransferTenSupport065
public import RankCompetition.NR01.TransferTenSupport066
public import RankCompetition.NR01.TransferTenSupport067
public import RankCompetition.NR01.TransferTenSupport068
public import RankCompetition.NR01.TransferTenSupport069

/-! Certified support rows from 60 through 69. -/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Fast.Span060

theorem checked : Interval 60 70 :=
  (Interval.join (b := 65)
    (Interval.join (b := 62)
      (Interval.join (b := 61)
        (Interval.one Support060.checked)
        (Interval.one Support061.checked))
      (Interval.join (b := 63)
        (Interval.one Support062.checked)
        (Interval.join (b := 64)
          (Interval.one Support063.checked)
          (Interval.one Support064.checked))))
    (Interval.join (b := 67)
      (Interval.join (b := 66)
        (Interval.one Support065.checked)
        (Interval.one Support066.checked))
      (Interval.join (b := 68)
        (Interval.one Support067.checked)
        (Interval.join (b := 69)
          (Interval.one Support068.checked)
          (Interval.one Support069.checked)))))

end RankCompetition.NR01.Odd.Ten.Fast.Span060
