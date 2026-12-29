module

public import RankCompetition.NR01.TransferTenInterval
public import RankCompetition.NR01.TransferTenSupport090
public import RankCompetition.NR01.TransferTenSupport091
public import RankCompetition.NR01.TransferTenSupport092
public import RankCompetition.NR01.TransferTenSupport093
public import RankCompetition.NR01.TransferTenSupport094
public import RankCompetition.NR01.TransferTenSupport095
public import RankCompetition.NR01.TransferTenSupport096
public import RankCompetition.NR01.TransferTenSupport097
public import RankCompetition.NR01.TransferTenSupport098
public import RankCompetition.NR01.TransferTenSupport099

/-! Certified support rows from 90 through 99. -/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Fast.Span090

theorem checked : Interval 90 100 :=
  (Interval.join (b := 95)
    (Interval.join (b := 92)
      (Interval.join (b := 91)
        (Interval.one Support090.checked)
        (Interval.one Support091.checked))
      (Interval.join (b := 93)
        (Interval.one Support092.checked)
        (Interval.join (b := 94)
          (Interval.one Support093.checked)
          (Interval.one Support094.checked))))
    (Interval.join (b := 97)
      (Interval.join (b := 96)
        (Interval.one Support095.checked)
        (Interval.one Support096.checked))
      (Interval.join (b := 98)
        (Interval.one Support097.checked)
        (Interval.join (b := 99)
          (Interval.one Support098.checked)
          (Interval.one Support099.checked)))))

end RankCompetition.NR01.Odd.Ten.Fast.Span090
