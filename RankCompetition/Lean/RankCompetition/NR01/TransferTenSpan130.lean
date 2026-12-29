module

public import RankCompetition.NR01.TransferTenInterval
public import RankCompetition.NR01.TransferTenSupport130
public import RankCompetition.NR01.TransferTenSupport131
public import RankCompetition.NR01.TransferTenSupport132
public import RankCompetition.NR01.TransferTenSupport133
public import RankCompetition.NR01.TransferTenSupport134
public import RankCompetition.NR01.TransferTenSupport135
public import RankCompetition.NR01.TransferTenSupport136
public import RankCompetition.NR01.TransferTenSupport137
public import RankCompetition.NR01.TransferTenSupport138

/-! Certified support rows from 130 through 138. -/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Fast.Span130

theorem checked : Interval 130 139 :=
  (Interval.join (b := 134)
    (Interval.join (b := 132)
      (Interval.join (b := 131)
        (Interval.one Support130.checked)
        (Interval.one Support131.checked))
      (Interval.join (b := 133)
        (Interval.one Support132.checked)
        (Interval.one Support133.checked)))
    (Interval.join (b := 136)
      (Interval.join (b := 135)
        (Interval.one Support134.checked)
        (Interval.one Support135.checked))
      (Interval.join (b := 137)
        (Interval.one Support136.checked)
        (Interval.join (b := 138)
          (Interval.one Support137.checked)
          (Interval.one Support138.checked)))))

end RankCompetition.NR01.Odd.Ten.Fast.Span130
