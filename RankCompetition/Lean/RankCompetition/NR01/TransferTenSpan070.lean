module

public import RankCompetition.NR01.TransferTenInterval
public import RankCompetition.NR01.TransferTenSupport070
public import RankCompetition.NR01.TransferTenSupport071
public import RankCompetition.NR01.TransferTenSupport072
public import RankCompetition.NR01.TransferTenSupport073
public import RankCompetition.NR01.TransferTenSupport074
public import RankCompetition.NR01.TransferTenSupport075
public import RankCompetition.NR01.TransferTenSupport076
public import RankCompetition.NR01.TransferTenSupport077
public import RankCompetition.NR01.TransferTenSupport078
public import RankCompetition.NR01.TransferTenSupport079

/-! Certified support rows from 70 through 79. -/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Fast.Span070

theorem checked : Interval 70 80 :=
  (Interval.join (b := 75)
    (Interval.join (b := 72)
      (Interval.join (b := 71)
        (Interval.one Support070.checked)
        (Interval.one Support071.checked))
      (Interval.join (b := 73)
        (Interval.one Support072.checked)
        (Interval.join (b := 74)
          (Interval.one Support073.checked)
          (Interval.one Support074.checked))))
    (Interval.join (b := 77)
      (Interval.join (b := 76)
        (Interval.one Support075.checked)
        (Interval.one Support076.checked))
      (Interval.join (b := 78)
        (Interval.one Support077.checked)
        (Interval.join (b := 79)
          (Interval.one Support078.checked)
          (Interval.one Support079.checked)))))

end RankCompetition.NR01.Odd.Ten.Fast.Span070
