module

public import RankCompetition.NR01.GaleForest
public import RankCompetition.NR01.GaleRaw

/-!
Elimination for support list 1 with 26 entries.
The bits of q describe the tests. They are checked separately
against the signs and the roster. No computation outside the kernel
is used to prove that every branch closes.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
noncomputable section

namespace RankCompetition.NR01.Gale.Run01

def q : ℕ :=
  0x3f00000000685284205100a108100805100400000094a14810a200520420040a2008000000fc00000092852108844048420402084401000000614a120448808481080104880200000003f00000452850422810141081008281004000008a14a081142028204200414200800038e38e0000150005400006015000400000601080002a000a80000902a00080000090204020820dc0000054001502a400054010202a4004000000a8002a0158000a80201015800800061869a00000015a950001000015900000100127ff0002a56a000200002a60000020021014514330000000000055590000000550000a99000000000000aaa60000000aa00005660001041677ff00000000000056a56a65500000005000000000000000a95a959aa0000000a00b2cb0d7ff00000000000000000000055595665000000000000000000000000aaa6a99a

def table := tape (catalogue 1) q

def part0 : List Task :=
  [ ⟨24, 0, 0x3fffffe, 0x0, 0x0⟩ ]

theorem checked0 : Ready (build table) part0 :=
  ready (by decide +kernel)

def part1 : List Task :=
  [ ⟨24, 1, 0x3fffffc, 0x0, 0x0⟩ ]

theorem checked1 : Ready (build table) part1 :=
  ready (by decide +kernel)

theorem closed : NoChain table 26 :=
  finish_roots (Ready.join checked0 checked1) (by decide +kernel)

end RankCompetition.NR01.Gale.Run01
