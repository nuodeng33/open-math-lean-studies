module

public import RankCompetition.NR01.TransferTenInterval
public import RankCompetition.NR01.TransferTenSpan000
public import RankCompetition.NR01.TransferTenSpan010
public import RankCompetition.NR01.TransferTenSpan020
public import RankCompetition.NR01.TransferTenSpan030
public import RankCompetition.NR01.TransferTenSpan040
public import RankCompetition.NR01.TransferTenSpan050
public import RankCompetition.NR01.TransferTenSpan060
public import RankCompetition.NR01.TransferTenSpan070
public import RankCompetition.NR01.TransferTenSpan080
public import RankCompetition.NR01.TransferTenSpan090
public import RankCompetition.NR01.TransferTenSpan100
public import RankCompetition.NR01.TransferTenSpan110
public import RankCompetition.NR01.TransferTenSpan120
public import RankCompetition.NR01.TransferTenSpan130

/-! Certification of all 139 support rows. -/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Fast

theorem all_rows : Interval 0 139 :=
  (Interval.join (b := 70)
    (Interval.join (b := 30)
      (Interval.join (b := 10)
        Span000.checked
        (Interval.join (b := 20)
          Span010.checked
          Span020.checked))
      (Interval.join (b := 50)
        (Interval.join (b := 40)
          Span030.checked
          Span040.checked)
        (Interval.join (b := 60)
          Span050.checked
          Span060.checked)))
    (Interval.join (b := 100)
      (Interval.join (b := 80)
        Span070.checked
        (Interval.join (b := 90)
          Span080.checked
          Span090.checked))
      (Interval.join (b := 120)
        (Interval.join (b := 110)
          Span100.checked
          Span110.checked)
        (Interval.join (b := 130)
          Span120.checked
          Span130.checked))))

theorem certified : ∀ i < 139, Certified i :=
  fun i hi => all_rows i (Nat.zero_le _) hi

end RankCompetition.NR01.Odd.Ten.Fast
