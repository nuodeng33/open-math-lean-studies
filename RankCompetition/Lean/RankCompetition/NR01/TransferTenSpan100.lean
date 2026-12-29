module

public import RankCompetition.NR01.TransferTenInterval
public import RankCompetition.NR01.TransferTenSupport100
public import RankCompetition.NR01.TransferTenSupport101
public import RankCompetition.NR01.TransferTenSupport102
public import RankCompetition.NR01.TransferTenSupport103
public import RankCompetition.NR01.TransferTenSupport104
public import RankCompetition.NR01.TransferTenSupport105
public import RankCompetition.NR01.TransferTenSupport106
public import RankCompetition.NR01.TransferTenSupport107
public import RankCompetition.NR01.TransferTenSupport108
public import RankCompetition.NR01.TransferTenSupport109

/-! Certified support rows from 100 through 109. -/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Fast.Span100

theorem checked : Interval 100 110 :=
  (Interval.join (b := 105)
    (Interval.join (b := 102)
      (Interval.join (b := 101)
        (Interval.one Support100.checked)
        (Interval.one Support101.checked))
      (Interval.join (b := 103)
        (Interval.one Support102.checked)
        (Interval.join (b := 104)
          (Interval.one Support103.checked)
          (Interval.one Support104.checked))))
    (Interval.join (b := 107)
      (Interval.join (b := 106)
        (Interval.one Support105.checked)
        (Interval.one Support106.checked))
      (Interval.join (b := 108)
        (Interval.one Support107.checked)
        (Interval.join (b := 109)
          (Interval.one Support108.checked)
          (Interval.one Support109.checked)))))

end RankCompetition.NR01.Odd.Ten.Fast.Span100
