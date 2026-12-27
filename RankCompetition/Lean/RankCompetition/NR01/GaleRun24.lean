module

public import RankCompetition.NR01.GaleForest
public import RankCompetition.NR01.GaleRaw

/-!
Elimination for support list 24 with 26 entries.
The bits of q describe the tests. They are checked separately
against the signs and the roster. No computation outside the kernel
is used to prove that every branch closes.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
noncomputable section

namespace RankCompetition.NR01.Gale.Run24

def q : ℕ :=
  0x3fc00000000264850248408140400140400100000001984a018480428080028080020000003fc00000019128411210221010021010004000000262148221201120200120200080003c3c38000001050018500400060420060420100000020a0024a008000908100908102000202037800000405290050108a40100a401000400000080a1600a020458020058020008000383a74000001a50040059000100480100480100000025a00800a600020084020084020012120c60000000056400005400a64000a64000400000000a980000a80059800059800080004058f7fffc000001a5a654000014000014001000000000025a59a8000028000028002009090217fffc00000000000159599400000299900000000000000002a6a668000001666004c4c1a000000000000000000000015959956667fffc000000000000000002a6a66a999

def table := tape (catalogue 24) q

def part0 : List Task :=
  [ ⟨23, 1, 0x3fffffc, 0x7fffc0000105051a804556804556955f, 0x0⟩,
    ⟨23, 20, 0x3effffe, 0x115400154d54286846c000005466, 0x0⟩,
    ⟨23, 3, 0x3fffff6, 0x7fffc0001405a51045406685406695d7, 0x0⟩,
    ⟨23, 12, 0x3ffeffe, 0x65140251751126246d000005466, 0x0⟩ ]

theorem checked0 : Ready (build table) part0 :=
  ready (by decide +kernel)

def part1 : List Task :=
  [ ⟨24, 1, 0x3fffffc, 0x0, 0x0⟩,
    ⟨23, 10, 0x3fffbfe, 0x7fffc401402515111242469242469d57, 0x0⟩,
    ⟨23, 7, 0x3ffff7e, 0x145059a8055d78015911646, 0x0⟩,
    ⟨23, 23, 0x37ffffe, 0x1184005d45942858478010011646, 0x0⟩,
    ⟨23, 8, 0x3fffefe, 0x1645a59045d0678590011646, 0x0⟩,
    ⟨23, 18, 0x3fbfffe, 0x7fffd10400154514284846a84846b557, 0x0⟩ ]

theorem checked1 : Ready (build table) part1 :=
  ready (by decide +kernel)

def part2 : List Task :=
  [ ⟨23, 15, 0x3ff7ffe, 0x2421406715911252479010011646, 0x0⟩,
    ⟨23, 5, 0x3ffffde, 0x5a1405a570456066c500005466, 0x0⟩,
    ⟨23, 2, 0x3fffffa, 0x500185055a80655ec005185466, 0x0⟩ ]

theorem checked2 : Ready (build table) part2 :=
  ready (by decide +kernel)

theorem closed : NoChain table 26 :=
  finish_roots (Ready.join (Ready.join checked0 checked1) checked2) (by decide +kernel)

end RankCompetition.NR01.Gale.Run24
