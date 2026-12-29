module

public import RankCompetition.NR01.TransferTenInterval
public import RankCompetition.NR01.TransferTenSupport050
public import RankCompetition.NR01.TransferTenSupport051
public import RankCompetition.NR01.TransferTenSupport052
public import RankCompetition.NR01.TransferTenSupport053
public import RankCompetition.NR01.TransferTenSupport054
public import RankCompetition.NR01.TransferTenSupport055
public import RankCompetition.NR01.TransferTenSupport056
public import RankCompetition.NR01.TransferTenSupport057
public import RankCompetition.NR01.TransferTenSupport058
public import RankCompetition.NR01.TransferTenSupport059

/-! Certified support rows from 50 through 59. -/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Fast.Span050

theorem checked : Interval 50 60 :=
  (Interval.join (b := 55)
    (Interval.join (b := 52)
      (Interval.join (b := 51)
        (Interval.one Support050.checked)
        (Interval.one Support051.checked))
      (Interval.join (b := 53)
        (Interval.one Support052.checked)
        (Interval.join (b := 54)
          (Interval.one Support053.checked)
          (Interval.one Support054.checked))))
    (Interval.join (b := 57)
      (Interval.join (b := 56)
        (Interval.one Support055.checked)
        (Interval.one Support056.checked))
      (Interval.join (b := 58)
        (Interval.one Support057.checked)
        (Interval.join (b := 59)
          (Interval.one Support058.checked)
          (Interval.one Support059.checked)))))

end RankCompetition.NR01.Odd.Ten.Fast.Span050
