module

public import RankCompetition.NR01.GaleForest
public import RankCompetition.NR01.GaleRaw

/-!
Elimination for support list 9 with 26 entries.
The bits of q describe the tests. They are checked separately
against the signs and the roster. No computation outside the kernel
is used to prove that every branch closes.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
noncomputable section

namespace RankCompetition.NR01.Gale.Run09

def q : ℕ :=
  0x3fc0000000068a1050a10408141000504001000000094520a0520804282000a080020000003fc000000924848448410221040084100040000006184848848201120800482000800000003e1000045141281410408a010028040010000008a28214282080450200140800200038380110000150150201501000804802012004000002a02a0102a0200040840102100800070738800000056a01000560004012010048010000000a9502000a900080210200840200242421e00000000055000005402a5000a940004000000000aa00000a8015a0005680008000c0c7e7fff000000056aa9540000500001400100000000000a9556a80000a000028002012929447fff00000000000001555a5000002a59000000000000000002aaa5a0000015a6009494a2000000000000000000000005556955a67fff0000000000000000000aaa96aa59

def table := tape (catalogue 9) q

def part0 : List Task :=
  [ ⟨23, 17, 0x3fdfffe, 0x6b04a5d04a001555584555610000, 0x0⟩,
    ⟨23, 7, 0x3ffff7e, 0x7fff0a29715002090454005170954251, 0x0⟩,
    ⟨23, 16, 0x3fefffe, 0x6b04a5504a001574a54550011584, 0x0⟩ ]

theorem checked0 : Ready (build table) part0 :=
  ready (by decide +kernel)

def part1 : List Task :=
  [ ⟨23, 25, 0x1fffffe, 0x9e522b5522004455584155610000, 0x0⟩,
    ⟨24, 1, 0x3fffffc, 0x0, 0x0⟩,
    ⟨23, 8, 0x3fffefe, 0xa2971500209045c2551500155a4, 0x0⟩,
    ⟨23, 24, 0x2fffffe, 0x9e522155220046d6254150011584, 0x0⟩,
    ⟨23, 4, 0x3ffffee, 0xa0021529756ac55584155610000, 0x0⟩ ]

theorem checked1 : Ready (build table) part1 :=
  ready (by decide +kernel)

def part2 : List Task :=
  [ ⟨23, 15, 0x3ff7ffe, 0x7fff6b04a5504a0015540045d2950a51, 0x0⟩,
    ⟨23, 5, 0x3ffffde, 0x7fff0a00215297560454004150978251, 0x0⟩,
    ⟨23, 23, 0x37ffffe, 0x7fff9e52215522004454004b58952251, 0x0⟩,
    ⟨23, 6, 0x3ffffbe, 0xa0021529756045425e150011586, 0x0⟩,
    ⟨23, 9, 0x3fffdfe, 0xa297170020904555a5155694000, 0x0⟩ ]

theorem checked2 : Ready (build table) part2 :=
  ready (by decide +kernel)

theorem closed : NoChain table 26 :=
  finish_roots (Ready.join (Ready.join checked0 checked1) checked2) (by decide +kernel)

end RankCompetition.NR01.Gale.Run09
