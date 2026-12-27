module

public import RankCompetition.NR01.GaleForest
public import RankCompetition.NR01.GaleRaw

/-!
Elimination for support list 17 with 26 entries.
The bits of q describe the tests. They are checked separately
against the signs and the roster. No computation outside the kernel
is used to prove that every branch closes.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
noncomputable section

namespace RankCompetition.NR01.Gale.Run17

def q : ℕ :=
  0x3fc00000000950922092204014100050400100000006a06110611080282000a080020000003fc00000068444884488102104008410004000000948884488442012080048200080003c3c380000040114001400040041280104a01000000802280028000800821402085020002020378000012901420142010a404029010004000002160281028102058080160200080010100870000056001500150040298000a60001000000a9002a002a008016400059000200030326100000006955000059400012000048004000000096aa0000a6800021000084008000c0d9e7fff00000006955a68000050000140010000000000096aa5940000a00002800200a8a8547fff00000000000001596550000029a5000000000000000002a69aa00000165a0054542a0000000000000000000000056595565a7fff0000000000000000000a9a6aa9a5

def table := tape (catalogue 17) q

def part0 : List Task :=
  [ ⟨23, 6, 0x3ffffbe, 0x1516ab0001068555e1145105458, 0x0⟩,
    ⟨23, 7, 0x3ffff7e, 0x1142a142a5dc01655005954000, 0x0⟩,
    ⟨24, 1, 0x3fffffc, 0x0, 0x0⟩,
    ⟨23, 20, 0x3effffe, 0x7fff4a1553a411084801441a1d586125, 0x0⟩ ]

theorem checked0 : Ready (build table) part0 :=
  ready (by decide +kernel)

def part1 : List Task :=
  [ ⟨23, 13, 0x3ffdffe, 0x149946e004424925d61405105458, 0x0⟩,
    ⟨23, 5, 0x3ffffde, 0x7fff01516ab0001068514411557841a5, 0x0⟩,
    ⟨23, 21, 0x3dffffe, 0x4a1553a411084a87561005105458, 0x0⟩,
    ⟨23, 1, 0x3fffffc, 0x7fff001142a142a55c014410155ac125, 0x0⟩,
    ⟨23, 12, 0x3ffeffe, 0x7fff149946e004424901441497584925, 0x0⟩ ]

theorem checked1 : Ready (build table) part1 :=
  ready (by decide +kernel)

def part2 : List Task :=
  [ ⟨23, 24, 0x2fffffe, 0x4a1753a611084801655005954000, 0x0⟩,
    ⟨23, 2, 0x3fffffa, 0x1142a142a55c0556b00510545a, 0x0⟩,
    ⟨23, 9, 0x3fffdfe, 0x1716ab000106859655165954000, 0x0⟩,
    ⟨23, 16, 0x3fefffe, 0x9499c6e084424901655405954000, 0x0⟩ ]

theorem checked2 : Ready (build table) part2 :=
  ready (by decide +kernel)

theorem closed : NoChain table 26 :=
  finish_roots (Ready.join (Ready.join checked0 checked1) checked2) (by decide +kernel)

end RankCompetition.NR01.Gale.Run17
