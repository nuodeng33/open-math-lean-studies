module

public import RankCompetition.NR01.GaleEightSound
public import RankCompetition.NR01.GaleEightBook
public import RankCompetition.NR01.GaleEightDryA
public import RankCompetition.NR01.GaleEightDryB
public import RankCompetition.NR01.GaleEightDryC

/-! Thirteen rosters have no surviving path of length seventeen, even before using distances. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Small

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace EightTest

variable {n : ℕ} [NeZero n]

namespace C00

private theorem valid : validSmall 8 (book8 0) q := by decide +kernel

private theorem agreement :
    Path.agrees board (tape (book8 0) q) (book8 0).size := by decide +kernel

theorem excluded (hn : 17 ≤ n) : ¬ Occurs n 8 (book8 0) :=
  blocked (d:=15) hn valid agreement checked

end C00

namespace C01

private theorem valid : validSmall 8 (book8 1) q := by decide +kernel

private theorem agreement :
    Path.agrees board (tape (book8 1) q) (book8 1).size := by decide +kernel

theorem excluded (hn : 17 ≤ n) : ¬ Occurs n 8 (book8 1) :=
  blocked (d:=15) hn valid agreement checked

end C01

namespace C02

private theorem valid : validSmall 8 (book8 2) q := by decide +kernel

private theorem agreement :
    Path.agrees board (tape (book8 2) q) (book8 2).size := by decide +kernel

theorem excluded (hn : 17 ≤ n) : ¬ Occurs n 8 (book8 2) :=
  blocked (d:=15) hn valid agreement checked

end C02

namespace C03

private theorem valid : validSmall 8 (book8 3) q := by decide +kernel

private theorem agreement :
    Path.agrees board (tape (book8 3) q) (book8 3).size := by decide +kernel

theorem excluded (hn : 17 ≤ n) : ¬ Occurs n 8 (book8 3) :=
  blocked (d:=15) hn valid agreement checked

end C03

namespace C04

private theorem valid : validSmall 8 (book8 4) q := by decide +kernel

private theorem agreement :
    Path.agrees board (tape (book8 4) q) (book8 4).size := by decide +kernel

theorem excluded (hn : 17 ≤ n) : ¬ Occurs n 8 (book8 4) :=
  blocked (d:=15) hn valid agreement checked

end C04

namespace C05

private theorem valid : validSmall 8 (book8 5) q := by decide +kernel

private theorem agreement :
    Path.agrees board (tape (book8 5) q) (book8 5).size := by decide +kernel

theorem excluded (hn : 17 ≤ n) : ¬ Occurs n 8 (book8 5) :=
  blocked (d:=15) hn valid agreement checked

end C05

namespace C06

private theorem valid : validSmall 8 (book8 6) q := by decide +kernel

private theorem agreement :
    Path.agrees board (tape (book8 6) q) (book8 6).size := by decide +kernel

theorem excluded (hn : 17 ≤ n) : ¬ Occurs n 8 (book8 6) :=
  blocked (d:=15) hn valid agreement checked

end C06

namespace C07

private theorem valid : validSmall 8 (book8 7) q := by decide +kernel

private theorem agreement :
    Path.agrees board (tape (book8 7) q) (book8 7).size := by decide +kernel

theorem excluded (hn : 17 ≤ n) : ¬ Occurs n 8 (book8 7) :=
  blocked (d:=15) hn valid agreement checked

end C07

namespace C08

private theorem valid : validSmall 8 (book8 8) q := by decide +kernel

private theorem agreement :
    Path.agrees board (tape (book8 8) q) (book8 8).size := by decide +kernel

theorem excluded (hn : 17 ≤ n) : ¬ Occurs n 8 (book8 8) :=
  blocked (d:=15) hn valid agreement checked

end C08

namespace C10

private theorem valid : validSmall 8 (book8 10) q := by decide +kernel

private theorem agreement :
    Path.agrees board (tape (book8 10) q) (book8 10).size := by decide +kernel

theorem excluded (hn : 17 ≤ n) : ¬ Occurs n 8 (book8 10) :=
  blocked (d:=15) hn valid agreement checked

end C10

namespace C11

private theorem valid : validSmall 8 (book8 11) q := by decide +kernel

private theorem agreement :
    Path.agrees board (tape (book8 11) q) (book8 11).size := by decide +kernel

theorem excluded (hn : 17 ≤ n) : ¬ Occurs n 8 (book8 11) :=
  blocked (d:=15) hn valid agreement checked

end C11

namespace C12

private theorem valid : validSmall 8 (book8 12) q := by decide +kernel

private theorem agreement :
    Path.agrees board (tape (book8 12) q) (book8 12).size := by decide +kernel

theorem excluded (hn : 17 ≤ n) : ¬ Occurs n 8 (book8 12) :=
  blocked (d:=15) hn valid agreement checked

end C12

namespace C14

private theorem valid : validSmall 8 (book8 14) q := by decide +kernel

private theorem agreement :
    Path.agrees board (tape (book8 14) q) (book8 14).size := by decide +kernel

theorem excluded (hn : 17 ≤ n) : ¬ Occurs n 8 (book8 14) :=
  blocked (d:=15) hn valid agreement checked

end C14

end EightTest

end RankCompetition.NR01.Gale.Small
