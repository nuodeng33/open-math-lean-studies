module

public import RankCompetition.NR01.GaleForest
public import RankCompetition.NR01.GaleRaw

/-!
Elimination for support list 20 with 26 entries.
The bits of q describe the tests. They are checked separately
against the signs and the roster. No computation outside the kernel
is used to prove that every branch closes.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
noncomputable section

namespace RankCompetition.NR01.Gale.Run20

def q : ℕ :=
  0x3fc0000000099214050100921020805010040000000661280a020061201040a020080000003fc000000644a1084040448408208404010000000988520480808848041048080200003c3c38000004140060181014010000018100408000082800902420280200000242008040202037800001014a429004014042082900401000000202858160080280810416008020000383a74000006940100401001640000040100427fff0968020080200298000008020081012120c60000000159002990000150200299001000000002a60016600002a01001660020009090210000000000565660000005500000a6600000000000a9a99000000aa0000059900004058f7fff000000000006969955500000000500000000000000096966aaa00000000a004c4c1a7fff000000000000000000056566599500000000000000000000000a9a99a66a

def table := tape (catalogue 20) q

def part0 : List Task :=
  [ ⟨23, 1, 0x3fffffc, 0x40115514146aab01155557a, 0x0⟩,
    ⟨23, 20, 0x3effffe, 0x7fff455000a1a11553550ea000005191, 0x0⟩,
    ⟨23, 3, 0x3fffff6, 0x5015019169441ae15019575a, 0x0⟩,
    ⟨23, 12, 0x3ffeffe, 0x7fff19450049891945d44ba400005191, 0x0⟩ ]

theorem checked0 : Ready (build table) part0 :=
  ready (by decide +kernel)

def part1 : List Task :=
  [ ⟨24, 1, 0x3fffffc, 0x0, 0x0⟩,
    ⟨23, 10, 0x3fffbfe, 0x10050049091945444ba49091755a, 0x0⟩,
    ⟨23, 7, 0x3ffff7e, 0x50157514166aab005645914, 0x0⟩,
    ⟨23, 23, 0x37ffffe, 0x461001a1611751650ea004005914, 0x0⟩,
    ⟨23, 8, 0x3fffefe, 0x5917419169641ae164005914, 0x0⟩,
    ⟨23, 18, 0x3fbfffe, 0x441000a1211551450eaa1211d55a, 0x0⟩ ]

theorem checked1 : Ready (build table) part1 :=
  ready (by decide +kernel)

def part2 : List Task :=
  [ ⟨23, 15, 0x3ff7ffe, 0x908501494919c5644ba404005914, 0x0⟩,
    ⟨23, 5, 0x3ffffde, 0x7fff016850158191695c1ae140005191, 0x0⟩,
    ⟨23, 2, 0x3fffffa, 0x7fff0140060195714156aab001465191, 0x0⟩ ]

theorem checked2 : Ready (build table) part2 :=
  ready (by decide +kernel)

theorem closed : NoChain table 26 :=
  finish_roots (Ready.join (Ready.join checked0 checked1) checked2) (by decide +kernel)

end RankCompetition.NR01.Gale.Run20
