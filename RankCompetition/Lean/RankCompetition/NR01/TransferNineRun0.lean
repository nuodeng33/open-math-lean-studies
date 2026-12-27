module

public import RankCompetition.NR01.TransferNineRegistry
public import RankCompetition.NR01.TransferNineStack0
public import RankCompetition.NR01.TransferNineLookup0

/-! Verification for the first list. Each branch checks the
possible omissions of triples from a suffix of the list.
The final conjunction includes every such branch. -/

@[expose] public section
set_option autoImplicit false
open Finset

namespace RankCompetition.NR01.Odd.Nine

namespace Run0
set_option maxHeartbeats 1800000

private theorem fork {s : List ℕ} {x t k : ℕ}
    (h : visit (check lookup0) s (k+1) x = true)
    (g : visit (check lookup0) s k (x ^^^ t) = true) :
    visit (check lookup0) (t::s) (k+1) x = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨h,g⟩

private theorem p0 : visit (check lookup0) (stack0.drop 10) 6
    (seed0) = true := by decide +kernel

private theorem p1 : visit (check lookup0) (stack0.drop 10) 5
    (seed0 ^^^ stack0[9]!) = true := by decide +kernel

private theorem p2 : visit (check lookup0) (stack0.drop 9) 5
    (seed0 ^^^ stack0[8]!) = true := by decide +kernel

private theorem p3 : visit (check lookup0) (stack0.drop 8) 5
    (seed0 ^^^ stack0[7]!) = true := by decide +kernel

private theorem p4 : visit (check lookup0) (stack0.drop 7) 5
    (seed0 ^^^ stack0[6]!) = true := by decide +kernel

private theorem p5 : visit (check lookup0) (stack0.drop 6) 5
    (seed0 ^^^ stack0[5]!) = true := by decide +kernel

private theorem p6 : visit (check lookup0) (stack0.drop 6) 5
    (seed0 ^^^ stack0[4]!) = true := by decide +kernel

private theorem p7 : visit (check lookup0) (stack0.drop 6) 4
    (seed0 ^^^ stack0[4]! ^^^ stack0[5]!) = true := by decide +kernel

private theorem p8 : visit (check lookup0) (stack0.drop 6) 5
    (seed0 ^^^ stack0[3]!) = true := by decide +kernel

private theorem p9 : visit (check lookup0) (stack0.drop 6) 4
    (seed0 ^^^ stack0[3]! ^^^ stack0[5]!) = true := by decide +kernel

private theorem p10 : visit (check lookup0) (stack0.drop 5) 4
    (seed0 ^^^ stack0[3]! ^^^ stack0[4]!) = true := by decide +kernel

private theorem p11 : visit (check lookup0) (stack0.drop 6) 5
    (seed0 ^^^ stack0[2]!) = true := by decide +kernel

private theorem p12 : visit (check lookup0) (stack0.drop 6) 4
    (seed0 ^^^ stack0[2]! ^^^ stack0[5]!) = true := by decide +kernel

private theorem p13 : visit (check lookup0) (stack0.drop 5) 4
    (seed0 ^^^ stack0[2]! ^^^ stack0[4]!) = true := by decide +kernel

private theorem p14 : visit (check lookup0) (stack0.drop 4) 4
    (seed0 ^^^ stack0[2]! ^^^ stack0[3]!) = true := by decide +kernel

private theorem p15 : visit (check lookup0) (stack0.drop 6) 5
    (seed0 ^^^ stack0[1]!) = true := by decide +kernel

private theorem p16 : visit (check lookup0) (stack0.drop 6) 4
    (seed0 ^^^ stack0[1]! ^^^ stack0[5]!) = true := by decide +kernel

private theorem p17 : visit (check lookup0) (stack0.drop 5) 4
    (seed0 ^^^ stack0[1]! ^^^ stack0[4]!) = true := by decide +kernel

private theorem p18 : visit (check lookup0) (stack0.drop 4) 4
    (seed0 ^^^ stack0[1]! ^^^ stack0[3]!) = true := by decide +kernel

private theorem p19 : visit (check lookup0) (stack0.drop 3) 4
    (seed0 ^^^ stack0[1]! ^^^ stack0[2]!) = true := by decide +kernel

private theorem p20 : visit (check lookup0) (stack0.drop 6) 5
    (seed0 ^^^ stack0[0]!) = true := by decide +kernel

private theorem p21 : visit (check lookup0) (stack0.drop 6) 4
    (seed0 ^^^ stack0[0]! ^^^ stack0[5]!) = true := by decide +kernel

private theorem p22 : visit (check lookup0) (stack0.drop 5) 4
    (seed0 ^^^ stack0[0]! ^^^ stack0[4]!) = true := by decide +kernel

private theorem p23 : visit (check lookup0) (stack0.drop 4) 4
    (seed0 ^^^ stack0[0]! ^^^ stack0[3]!) = true := by decide +kernel

private theorem p24 : visit (check lookup0) (stack0.drop 3) 4
    (seed0 ^^^ stack0[0]! ^^^ stack0[2]!) = true := by decide +kernel

private theorem p25 : visit (check lookup0) (stack0.drop 3) 4
    (seed0 ^^^ stack0[0]! ^^^ stack0[1]!) = true := by decide +kernel

private theorem p26 : visit (check lookup0) (stack0.drop 3) 3
    (seed0 ^^^ stack0[0]! ^^^ stack0[1]! ^^^ stack0[2]!) = true := by decide +kernel

theorem done : visit (check lookup0) ((pool false).map crown) 6 (columns (pool false)) = true := by
  rw [stack0_spec,seed0_spec]
  exact (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork p0 p1) p2) p3) p4) p5) (fork p6 p7)) (fork (fork p8 p9) p10)) (fork (fork (fork p11 p12) p13) p14)) (fork (fork (fork (fork p15 p16) p17) p18) p19)) (fork (fork (fork (fork (fork p20 p21) p22) p23) p24) (fork p25 p26)))

end Run0

end RankCompetition.NR01.Odd.Nine
