module

public import RankCompetition.NR01.TransferNineRegistry
public import RankCompetition.NR01.TransferNineStack1
public import RankCompetition.NR01.TransferNineLookup1

/-! Verification for the second list. Each branch checks the
possible omissions of triples from a suffix of the list.
The final conjunction includes every such branch. -/

@[expose] public section
set_option autoImplicit false
open Finset

namespace RankCompetition.NR01.Odd.Nine

namespace Run1
set_option maxHeartbeats 1800000

private theorem fork {s : List ℕ} {x t k : ℕ}
    (h : visit (check lookup1) s (k+1) x = true)
    (g : visit (check lookup1) s k (x ^^^ t) = true) :
    visit (check lookup1) (t::s) (k+1) x = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨h,g⟩

private theorem p0 : visit (check lookup1) (stack1.drop 11) 6
    (seed1) = true := by decide +kernel

private theorem p1 : visit (check lookup1) (stack1.drop 11) 5
    (seed1 ^^^ stack1[10]!) = true := by decide +kernel

private theorem p2 : visit (check lookup1) (stack1.drop 10) 5
    (seed1 ^^^ stack1[9]!) = true := by decide +kernel

private theorem p3 : visit (check lookup1) (stack1.drop 9) 5
    (seed1 ^^^ stack1[8]!) = true := by decide +kernel

private theorem p4 : visit (check lookup1) (stack1.drop 8) 5
    (seed1 ^^^ stack1[7]!) = true := by decide +kernel

private theorem p5 : visit (check lookup1) (stack1.drop 7) 5
    (seed1 ^^^ stack1[6]!) = true := by decide +kernel

private theorem p6 : visit (check lookup1) (stack1.drop 6) 5
    (seed1 ^^^ stack1[5]!) = true := by decide +kernel

private theorem p7 : visit (check lookup1) (stack1.drop 6) 5
    (seed1 ^^^ stack1[4]!) = true := by decide +kernel

private theorem p8 : visit (check lookup1) (stack1.drop 6) 4
    (seed1 ^^^ stack1[4]! ^^^ stack1[5]!) = true := by decide +kernel

private theorem p9 : visit (check lookup1) (stack1.drop 6) 5
    (seed1 ^^^ stack1[3]!) = true := by decide +kernel

private theorem p10 : visit (check lookup1) (stack1.drop 6) 4
    (seed1 ^^^ stack1[3]! ^^^ stack1[5]!) = true := by decide +kernel

private theorem p11 : visit (check lookup1) (stack1.drop 5) 4
    (seed1 ^^^ stack1[3]! ^^^ stack1[4]!) = true := by decide +kernel

private theorem p12 : visit (check lookup1) (stack1.drop 6) 5
    (seed1 ^^^ stack1[2]!) = true := by decide +kernel

private theorem p13 : visit (check lookup1) (stack1.drop 6) 4
    (seed1 ^^^ stack1[2]! ^^^ stack1[5]!) = true := by decide +kernel

private theorem p14 : visit (check lookup1) (stack1.drop 5) 4
    (seed1 ^^^ stack1[2]! ^^^ stack1[4]!) = true := by decide +kernel

private theorem p15 : visit (check lookup1) (stack1.drop 4) 4
    (seed1 ^^^ stack1[2]! ^^^ stack1[3]!) = true := by decide +kernel

private theorem p16 : visit (check lookup1) (stack1.drop 6) 5
    (seed1 ^^^ stack1[1]!) = true := by decide +kernel

private theorem p17 : visit (check lookup1) (stack1.drop 6) 4
    (seed1 ^^^ stack1[1]! ^^^ stack1[5]!) = true := by decide +kernel

private theorem p18 : visit (check lookup1) (stack1.drop 5) 4
    (seed1 ^^^ stack1[1]! ^^^ stack1[4]!) = true := by decide +kernel

private theorem p19 : visit (check lookup1) (stack1.drop 4) 4
    (seed1 ^^^ stack1[1]! ^^^ stack1[3]!) = true := by decide +kernel

private theorem p20 : visit (check lookup1) (stack1.drop 3) 4
    (seed1 ^^^ stack1[1]! ^^^ stack1[2]!) = true := by decide +kernel

private theorem p21 : visit (check lookup1) (stack1.drop 6) 5
    (seed1 ^^^ stack1[0]!) = true := by decide +kernel

private theorem p22 : visit (check lookup1) (stack1.drop 6) 4
    (seed1 ^^^ stack1[0]! ^^^ stack1[5]!) = true := by decide +kernel

private theorem p23 : visit (check lookup1) (stack1.drop 5) 4
    (seed1 ^^^ stack1[0]! ^^^ stack1[4]!) = true := by decide +kernel

private theorem p24 : visit (check lookup1) (stack1.drop 4) 4
    (seed1 ^^^ stack1[0]! ^^^ stack1[3]!) = true := by decide +kernel

private theorem p25 : visit (check lookup1) (stack1.drop 3) 4
    (seed1 ^^^ stack1[0]! ^^^ stack1[2]!) = true := by decide +kernel

private theorem p26 : visit (check lookup1) (stack1.drop 3) 4
    (seed1 ^^^ stack1[0]! ^^^ stack1[1]!) = true := by decide +kernel

private theorem p27 : visit (check lookup1) (stack1.drop 3) 3
    (seed1 ^^^ stack1[0]! ^^^ stack1[1]! ^^^ stack1[2]!) = true := by decide +kernel

theorem done : visit (check lookup1) ((pool true).map crown) 6 (columns (pool true)) = true := by
  rw [stack1_spec,seed1_spec]
  exact (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork p0 p1) p2) p3) p4) p5) p6) (fork p7 p8)) (fork (fork p9 p10) p11)) (fork (fork (fork p12 p13) p14) p15)) (fork (fork (fork (fork p16 p17) p18) p19) p20)) (fork (fork (fork (fork (fork p21 p22) p23) p24) p25) (fork p26 p27)))

end Run1

end RankCompetition.NR01.Odd.Nine
