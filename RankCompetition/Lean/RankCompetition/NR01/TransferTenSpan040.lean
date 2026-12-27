module

public import RankCompetition.NR01.TransferTenInterval
public import RankCompetition.NR01.TransferTenSupport040
public import RankCompetition.NR01.TransferTenSupport041
public import RankCompetition.NR01.TransferTenSupport042
public import RankCompetition.NR01.TransferTenSupport043
public import RankCompetition.NR01.TransferTenSupport044
public import RankCompetition.NR01.TransferTenSupport045
public import RankCompetition.NR01.TransferTenSupport046
public import RankCompetition.NR01.TransferTenSupport047
public import RankCompetition.NR01.TransferTenSupport048
public import RankCompetition.NR01.TransferTenSupport049

/-! Certified support rows from 40 through 49. -/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Fast.Span040

theorem checked : Interval 40 50 :=
  (Interval.join (b := 45)
    (Interval.join (b := 42)
      (Interval.join (b := 41)
        (Interval.one Support040.checked)
        (Interval.one Support041.checked))
      (Interval.join (b := 43)
        (Interval.one Support042.checked)
        (Interval.join (b := 44)
          (Interval.one Support043.checked)
          (Interval.one Support044.checked))))
    (Interval.join (b := 47)
      (Interval.join (b := 46)
        (Interval.one Support045.checked)
        (Interval.one Support046.checked))
      (Interval.join (b := 48)
        (Interval.one Support047.checked)
        (Interval.join (b := 49)
          (Interval.one Support048.checked)
          (Interval.one Support049.checked)))))

end RankCompetition.NR01.Odd.Ten.Fast.Span040
