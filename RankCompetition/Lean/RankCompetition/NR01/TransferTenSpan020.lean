module

public import RankCompetition.NR01.TransferTenInterval
public import RankCompetition.NR01.TransferTenSupport020
public import RankCompetition.NR01.TransferTenSupport021
public import RankCompetition.NR01.TransferTenSupport022
public import RankCompetition.NR01.TransferTenSupport023
public import RankCompetition.NR01.TransferTenSupport024
public import RankCompetition.NR01.TransferTenSupport025
public import RankCompetition.NR01.TransferTenSupport026
public import RankCompetition.NR01.TransferTenSupport027
public import RankCompetition.NR01.TransferTenSupport028
public import RankCompetition.NR01.TransferTenSupport029

/-! Certified support rows from 20 through 29. -/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Fast.Span020

theorem checked : Interval 20 30 :=
  (Interval.join (b := 25)
    (Interval.join (b := 22)
      (Interval.join (b := 21)
        (Interval.one Support020.checked)
        (Interval.one Support021.checked))
      (Interval.join (b := 23)
        (Interval.one Support022.checked)
        (Interval.join (b := 24)
          (Interval.one Support023.checked)
          (Interval.one Support024.checked))))
    (Interval.join (b := 27)
      (Interval.join (b := 26)
        (Interval.one Support025.checked)
        (Interval.one Support026.checked))
      (Interval.join (b := 28)
        (Interval.one Support027.checked)
        (Interval.join (b := 29)
          (Interval.one Support028.checked)
          (Interval.one Support029.checked)))))

end RankCompetition.NR01.Odd.Ten.Fast.Span020
