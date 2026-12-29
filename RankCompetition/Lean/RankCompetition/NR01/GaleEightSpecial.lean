module

public import RankCompetition.NR01.GaleEightBook
public import RankCompetition.NR01.GaleEightEliminate
public import RankCompetition.NR01.GaleEightLong09
public import RankCompetition.NR01.GaleEightLong13

/-! The two remaining lists use the singleton comparisons. Joining
the first-step intervals covers every ordered pair of initial choices. -/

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

namespace C09

private theorem valid : validSmall 8 (book8 9) q := by decide +kernel

private theorem agreement :
    Path.agrees board (tape (book8 9) q) (book8 9).size := by decide +kernel

private theorem scan : Path.Band board 20 15 done 0 128 :=
  (Path.Band.join (k:=19)
    (Path.Band.join (k:=14)
      (Path.Band.join (k:=6)
        (Path.band part0)
        (Path.band part1))
      (Path.Band.join (k:=16)
        (Path.band part2)
        (Path.band part3)))
    (Path.Band.join (k:=46)
      (Path.Band.join (k:=40)
        (Path.band part4)
        (Path.band part5))
      (Path.Band.join (k:=68)
        (Path.band part6)
        (Path.band part7))))

theorem excluded (hn : 17 ≤ n) : ¬ Occurs n 8 (book8 9) :=
  ruled_out (hints:=hints) hn valid agreement (Path.Band.start scan)

end C09

namespace C13

private theorem valid : validSmall 8 (book8 13) q := by decide +kernel

private theorem agreement :
    Path.agrees board (tape (book8 13) q) (book8 13).size := by decide +kernel

private theorem scan : Path.Band board 20 15 done 0 128 :=
  (Path.Band.join (k:=18)
    (Path.Band.join (k:=13)
      (Path.Band.join (k:=6)
        (Path.band part0)
        (Path.band part1))
      (Path.Band.join (k:=15)
        (Path.band part2)
        (Path.Band.join (k:=17)
          (Path.band part3)
          (Path.band part4))))
    (Path.Band.join (k:=39)
      (Path.Band.join (k:=19)
        (Path.band part5)
        (Path.Band.join (k:=35)
          (Path.band part6)
          (Path.band part7)))
      (Path.Band.join (k:=46)
        (Path.band part8)
        (Path.Band.join (k:=67)
          (Path.band part9)
          (Path.band part10)))))

theorem excluded (hn : 17 ≤ n) : ¬ Occurs n 8 (book8 13) :=
  ruled_out (hints:=hints) hn valid agreement (Path.Band.start scan)

end C13

end EightTest

end RankCompetition.NR01.Gale.Small
