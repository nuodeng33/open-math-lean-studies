module

public import RankCompetition.NR01.GaleForest
public import RankCompetition.NR01.GaleRaw

/-!
Elimination for support list 12 with 27 entries.
The bits of q describe the tests. They are checked separately
against the signs and the roster. No computation outside the kernel
is used to prove that every branch closes.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
noncomputable section

namespace RankCompetition.NR01.Gale.Run12

def q : ℕ :=
  0x7f00000000254248814100922040201410040000001a818442820061108010282008000000fe0000001a11122210404488100821040100000025222111208088442004120802000078f1f00000100450000412140004000041204080002008a000082128000800008210804040818e000004a40508a404014201020a404010000008580a045808028102010580802000204061c0000158005402980015004080298004000002a400a80164002a00804016400800060d4da0000001a5540001000059400000100127ffc0025aa800020000a680000020021014281930000000000159650000001540000a69000000000002a69a0000002a80000596000102b277ffc000000000006955a69540000000500000000000000096aa596a80000000a00b1606d7ffc0000000000000000000159655965000000000000000000000002a69aa69a

def table := tape (catalogue 12) q

def part0 : List Task :=
  [ ⟨24, 1, 0x7fffffc, 0x0, 0x0⟩,
    ⟨23, 9, 0x7fffcfa, 0x400000575142a596ac05755dde, 0x0⟩,
    ⟨23, 11, 0x7fff6de, 0x5800045c191681596b85c195f5e, 0x0⟩ ]

theorem checked0 : Ready (build table) part0 :=
  ready (by decide +kernel)

def part1 : List Task :=
  [ ⟨23, 2, 0x7fffffa, 0x400000554142a516ac055455da, 0x0⟩,
    ⟨23, 1, 0x7fffffc, 0x7ffc000500004121400556a80412557b, 0x0⟩ ]

theorem checked1 : Ready (build table) part1 :=
  ready (by decide +kernel)

def part2 : List Task :=
  [ ⟨23, 5, 0x7ffffde, 0x50000454181681516b85418575a, 0x0⟩,
    ⟨23, 8, 0x7fffefe, 0x4111400596a804115d5e, 0x0⟩ ]

theorem checked2 : Ready (build table) part2 :=
  ready (by decide +kernel)

def part3 : List Task :=
  [ ⟨23, 13, 0x7ffdffe, 0x500011124909444516e92490755a, 0x0⟩,
    ⟨23, 20, 0x7effffe, 0x1001044286105510517aa8610d55a, 0x0⟩,
    ⟨24, 2, 0x7fffff8, 0x0, 0x0⟩ ]

theorem checked3 : Ready (build table) part3 :=
  ready (by decide +kernel)

theorem closed : NoChain table 27 :=
  finish_roots (Ready.join (Ready.join checked0 checked1) (Ready.join checked2 checked3)) (by decide +kernel)

end RankCompetition.NR01.Gale.Run12
