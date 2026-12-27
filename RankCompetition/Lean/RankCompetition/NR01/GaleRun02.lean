module

public import RankCompetition.NR01.GaleForest
public import RankCompetition.NR01.GaleRaw

/-!
Elimination for support list 2 with 27 entries.
The bits of q describe the tests. They are checked separately
against the signs and the roster. No computation outside the kernel
is used to prove that every branch closes.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
noncomputable section

namespace RankCompetition.NR01.Gale.Run02

def q : ℕ :=
  0x7f000000001a14a10828420401440014400100000025285204148108028800288002000000fe00000024a148421210810211002110004000001852848121204201220012200080000001fc0000114a141085042040a0400a0400100000228528204a0810805080050800200070e1c300000540015000540010001a0001a00400000a8002a000a8002000250002500800408103f00000150005400150040a9000a900010000002a000a8002a008056000560002000c1832c000000056a54000056400048000480040000000a95a80000a980008400084008003060d37ffc000000015a95a980001400014001000000000002a56a564000280002800202a54a8a7ffc0000000000000015565400002a650000000000000000002aa9a80000159a0152a5450000000000000000000000015565559a7ffc00000000000000000002aa9aaa65

def table := tape (catalogue 2) q

def part0 : List Task :=
  [ ⟨23, 6, 0x7ffffbe, 0x7ffc00500004a56b5445540055d28265, 0x0⟩,
    ⟨23, 14, 0x7ffbffc, 0x105204012156e5452752905401512, 0x0⟩,
    ⟨23, 6, 0x7ffff3c, 0x7ffc00500004a56b54455d2855d29777, 0x0⟩,
    ⟨23, 13, 0x7ff9ffc, 0x7ffd05204012156e5452752927529d77, 0x0⟩ ]

theorem checked0 : Ready (build table) part0 :=
  ready (by decide +kernel)

def part1 : List Task :=
  [ ⟨23, 13, 0x7ffdffe, 0x7ffd05204012156e5450540127528865, 0x0⟩,
    ⟨23, 4, 0x7ffffee, 0x7ffc00000000056a5640565005778065, 0x0⟩,
    ⟨23, 20, 0x7cffffc, 0x7ffc52850041457a5468d52a8d52b577, 0x0⟩,
    ⟨23, 22, 0x7affffa, 0x7ffc528515e9457ad5c054068d5ae065, 0x0⟩,
    ⟨23, 14, 0x7ff9ffc, 0x7ffd05204012156e5452752927529d77, 0x0⟩,
    ⟨23, 21, 0x7cffffc, 0x7ffc52850041457a5468d52a8d52b577, 0x0⟩ ]

theorem checked1 : Ready (build table) part1 :=
  ready (by decide +kernel)

def part2 : List Task :=
  [ ⟨23, 20, 0x7effffe, 0x7ffc52850041457a544054028d52a065, 0x0⟩,
    ⟨23, 1, 0x7fffffc, 0x7ffc00000000056a5440552805529577, 0x0⟩,
    ⟨23, 21, 0x7dffffc, 0x52850041457a5468d52805401512, 0x0⟩,
    ⟨23, 15, 0x7ff5ffa, 0x7ffd052855ba156e75d05405275ac865, 0x0⟩,
    ⟨23, 3, 0x7fffff0, 0x7ffc000015a8056a55c055ac055ad57f, 0x0⟩,
    ⟨23, 2, 0x7fffff0, 0x7ffc000015a8056a55c055ac055ad57f, 0x0⟩ ]

theorem checked2 : Ready (build table) part2 :=
  ready (by decide +kernel)

def part3 : List Task :=
  [ ⟨23, 7, 0x7ffff7c, 0x500004a56b54455d2855401512, 0x0⟩,
    ⟨23, 2, 0x7fffffa, 0x7ffc000015a8056a55c05404055ac065, 0x0⟩,
    ⟨24, 2, 0x7fffff8, 0x0, 0x0⟩,
    ⟨23, 4, 0x7ffffec, 0x56a5640577805651592, 0x0⟩,
    ⟨23, 8, 0x7fffeba, 0x7ffc005295aca56b5dc5540455dac265, 0x0⟩ ]

theorem checked3 : Ready (build table) part3 :=
  ready (by decide +kernel)

def part4 : List Task :=
  [ ⟨23, 3, 0x7fffff4, 0x15a8056a55c055ac0540551a, 0x0⟩,
    ⟨23, 7, 0x7ffff3c, 0x7ffc00500004a56b54455d2855d29777, 0x0⟩,
    ⟨23, 5, 0x7ffffca, 0x7ffc000015a8056a57c05654057fc065, 0x0⟩ ]

theorem checked4 : Ready (build table) part4 :=
  ready (by decide +kernel)

theorem closed : NoChain table 27 :=
  finish_roots
    (Ready.join
    (Ready.join
    (Ready.join checked0 checked1)
    (Ready.join checked2 checked3)) checked4) (by decide +kernel)

end RankCompetition.NR01.Gale.Run02
