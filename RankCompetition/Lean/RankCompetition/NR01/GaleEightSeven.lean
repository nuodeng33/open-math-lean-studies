module

public import RankCompetition.NR01.GaleEightCheckSeven
public import RankCompetition.NR01.GaleEightSound
public import RankCompetition.NR01.GaleSevenPack

/-! The eight checked seven-label boards eliminate all prefixes of length thirteen. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Small

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open SevenTest

variable {n : ℕ} [NeZero n]

private theorem valid0 : validSmall 7 (book7 0) C0.q := by decide +kernel

private theorem board0 :
    Path.agrees C0.board (tape (book7 0) C0.q) (book7 0).size := by decide +kernel

private theorem valid1 : validSmall 7 (book7 1) C1.q := by decide +kernel

private theorem board1 :
    Path.agrees C1.board (tape (book7 1) C1.q) (book7 1).size := by decide +kernel

private theorem valid2 : validSmall 7 (book7 2) C2.q := by decide +kernel

private theorem board2 :
    Path.agrees C2.board (tape (book7 2) C2.q) (book7 2).size := by decide +kernel

private theorem valid3 : validSmall 7 (book7 3) C3.q := by decide +kernel

private theorem board3 :
    Path.agrees C3.board (tape (book7 3) C3.q) (book7 3).size := by decide +kernel

private theorem valid4 : validSmall 7 (book7 4) C4.q := by decide +kernel

private theorem board4 :
    Path.agrees C4.board (tape (book7 4) C4.q) (book7 4).size := by decide +kernel

private theorem valid5 : validSmall 7 (book7 5) C5.q := by decide +kernel

private theorem board5 :
    Path.agrees C5.board (tape (book7 5) C5.q) (book7 5).size := by decide +kernel

private theorem valid6 : validSmall 7 (book7 6) C6.q := by decide +kernel

private theorem board6 :
    Path.agrees C6.board (tape (book7 6) C6.q) (book7 6).size := by decide +kernel

private theorem valid7 : validSmall 7 (book7 7) C7.q := by decide +kernel

private theorem board7 :
    Path.agrees C7.board (tape (book7 7) C7.q) (book7 7).size := by decide +kernel

theorem blocked7 (hn : 13 ≤ n) {i : ℕ} (hi : i < 8) : ¬ Occurs n 7 (book7 i) := by
  interval_cases i
  · exact blocked (d:=11) hn valid0 board0 C0.checked
  · exact blocked (d:=11) hn valid1 board1 C1.checked
  · exact blocked (d:=11) hn valid2 board2 C2.checked
  · exact blocked (d:=11) hn valid3 board3 C3.checked
  · exact blocked (d:=11) hn valid4 board4 C4.checked
  · exact blocked (d:=11) hn valid5 board5 C5.checked
  · exact blocked (d:=11) hn valid6 board6 C6.checked
  · exact blocked (d:=11) hn valid7 board7 C7.checked

end RankCompetition.NR01.Gale.Small
