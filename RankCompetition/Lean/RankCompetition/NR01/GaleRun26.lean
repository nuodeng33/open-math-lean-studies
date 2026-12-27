module

public import RankCompetition.NR01.GaleForest
public import RankCompetition.NR01.GaleRaw

/-!
Elimination for support list 26 with 26 entries.
The bits of q describe the tests. They are checked separately
against the signs and the roster. No computation outside the kernel
is used to prove that every branch closes.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
noncomputable section

namespace RankCompetition.NR01.Gale.Run26

def q : ℕ :=
  0x3fc00000000264850248408140400140400100000001984a018480428080028080020000003fc00000019128411210221010021010004000000262148221201120200120200080003c3c38000001050018500400060420060420100000020a0024a008000908100908102000202037800000405290050108a40100a401000400000080a1600a020458020058020008000303261000001a50040059000100480100480100000025a00800a600020084020084020010100870000000056400005400a64000a64000400000000a980000a8005980005980008000c0d9e7fffc000001a5a654000014000014001000000000025a59a800002800002800200a8a8547fffc00000000000159599400000299900000000000000002a6a6680000016660054542a000000000000000000000015959956667fffc000000000000000002a6a66a999

def table := tape (catalogue 26) q

def part0 : List Task :=
  [ ⟨23, 6, 0x3ffffbe, 0x5a1580006045657c4505185464, 0x0⟩,
    ⟨23, 7, 0x3ffff7e, 0x5001c505da8015994015994000, 0x0⟩,
    ⟨24, 1, 0x3fffffc, 0x0, 0x0⟩,
    ⟨23, 20, 0x3effffe, 0x7fffd154a1904844000518686d5c6119, 0x0⟩ ]

theorem checked0 : Ready (build table) part0 :=
  ready (by decide +kernel)

def part1 : List Task :=
  [ ⟨23, 13, 0x3ffdffe, 0x6514980124112675c5005185464, 0x0⟩,
    ⟨23, 5, 0x3ffffde, 0x7fffc05a1580006045051845657c4199, 0x0⟩,
    ⟨23, 21, 0x3dffffe, 0x1154a1904844286d5c4005185464, 0x0⟩,
    ⟨23, 1, 0x3fffffc, 0x7fffc0500185055a80051840655ec119, 0x0⟩,
    ⟨23, 12, 0x3ffeffe, 0x7fffc6514980124110051852675c4919, 0x0⟩ ]

theorem checked1 : Ready (build table) part1 :=
  ready (by decide +kernel)

def part2 : List Task :=
  [ ⟨23, 24, 0x2fffffe, 0x11d4a1d848440015994015994000, 0x0⟩,
    ⟨23, 2, 0x3fffffa, 0x500185055a80655ec005185466, 0x0⟩,
    ⟨23, 9, 0x3fffdfe, 0x5a17c000604595994595994000, 0x0⟩,
    ⟨23, 16, 0x3fefffe, 0x267149c212411015995015994000, 0x0⟩ ]

theorem checked2 : Ready (build table) part2 :=
  ready (by decide +kernel)

theorem closed : NoChain table 26 :=
  finish_roots (Ready.join (Ready.join checked0 checked1) checked2) (by decide +kernel)

end RankCompetition.NR01.Gale.Run26
