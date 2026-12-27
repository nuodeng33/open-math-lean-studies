module

public import RankCompetition.NR01.GaleForest
public import RankCompetition.NR01.GaleRaw

/-!
Elimination for support list 27 with 27 entries.
The bits of q describe the tests. They are checked separately
against the signs and the roster. No computation outside the kernel
is used to prove that every branch closes.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
noncomputable section

namespace RankCompetition.NR01.Gale.Run27

def q : ℕ :=
  0x7e000010000264850248408140400140400100000001984a01848042808002808002000001ff0000000191284112102210100210100040000002621482212011202001202000800071e0e0000001050018500400060420060420100000020a0024a0080009081009081020004100df000000405290050108a40100a401000400000080a1600a020458020058020008000c1c9c8000001a50040059000100480100480100000025a00800a6000200840200840200289030e0000000056400005400a64000a64000400000000a980000a80059800059800080020363e7fffc000001a5a654000014000014001000000000025a59a80000280000280020164a0a47fffc00000000000159599400000299900000000000000002a6a66800000166600025053000000000000000000000015959956667fffc000000000000000002a6a66a999

def table := tape (catalogue 27) q

def part0 : List Task :=
  [ ⟨23, 24, 0x6fffffe, 0x7fffd184005840042858452858453755, 0x0⟩,
    ⟨24, 2, 0x7fffff8, 0x0, 0x0⟩,
    ⟨23, 20, 0x3edfffe, 0x7ffffda5565a50055590013fda652991, 0x0⟩,
    ⟨23, 2, 0x7dffff8, 0x7fffd104a115451ea84d56a84d56b55f, 0x0⟩,
    ⟨23, 19, 0x5f5fffe, 0x7ffff5a5e95a50051015913a5fd52919, 0x0⟩ ]

theorem checked0 : Ready (build table) part0 :=
  ready (by decide +kernel)

def part1 : List Task :=
  [ ⟨23, 12, 0x7ffeffe, 0x7fffd505403555151000003a4a46a911, 0x0⟩,
    ⟨23, 18, 0x6f9fffe, 0x7ffff5a5405a50053a5a453a5a453f55, 0x0⟩,
    ⟨23, 16, 0x77ebffe, 0x7fffd755e9905a451005187a6f5c6919, 0x0⟩,
    ⟨23, 15, 0x7bf3ffe, 0x7fffd75540105a453a6a447a6a447d75, 0x0⟩,
    ⟨23, 13, 0x7dfcffe, 0x7fffd505403555153a4a46ba4a46bd57, 0x0⟩,
    ⟨23, 11, 0x3fff7be, 0x7fffd9de165848644590016df8656191, 0x0⟩,
    ⟨23, 10, 0x3fffbee, 0x7fffd984165de5944590012dd867a191, 0x0⟩,
    ⟨23, 9, 0x5fffdfc, 0x7fffd184a15d459e801591285dd7a119, 0x0⟩,
    ⟨23, 8, 0x77ffebe, 0x7fffd95eb59048644505186d6d7c6199, 0x0⟩,
    ⟨23, 7, 0x7bfff3e, 0x7fffd95e141048646d68646d686475f5, 0x0⟩,
    ⟨23, 5, 0x7dfffce, 0x7fffd9041415e5146d4866ad4866b5d7, 0x0⟩,
    ⟨23, 3, 0x77ffff4, 0x7fffd154a1954d5e800518686d5ee119, 0x0⟩ ]

theorem checked1 : Ready (build table) part1 :=
  ready (by decide +kernel)

def part2 : List Task :=
  [ ⟨24, 1, 0x7fffffc, 0x0, 0x0⟩,
    ⟨23, 23, 0x77ffffe, 0x7fffd154a1904844000518686d5c6119, 0x0⟩ ]

theorem checked2 : Ready (build table) part2 :=
  ready (by decide +kernel)

def part3 : List Task :=
  [ ⟨23, 22, 0x7bffffe, 0x7fffd154001048442868446868447575, 0x0⟩,
    ⟨23, 6, 0x7ffffbe, 0x7fffd95e141048644500006d68646191, 0x0⟩ ]

theorem checked3 : Ready (build table) part3 :=
  ready (by decide +kernel)

def part4 : List Task :=
  [ ⟨23, 14, 0x7ffbffe, 0x7fffd75540105a451000007a6a446911, 0x0⟩,
    ⟨23, 26, 0x3fffffe, 0x7fffd984165840044590012dd8652191, 0x0⟩ ]

theorem checked4 : Ready (build table) part4 :=
  ready (by decide +kernel)

def part5 : List Task :=
  [ ⟨23, 25, 0x5fffffe, 0x7fffd184a1584004001591285dd52119, 0x0⟩,
    ⟨23, 21, 0x7dffffe, 0x7fffd10400154514284846a84846b557, 0x0⟩ ]

theorem checked5 : Ready (build table) part5 :=
  ready (by decide +kernel)

def part6 : List Task :=
  [ ⟨23, 4, 0x7ffffee, 0x7fffd9041415e5144500002d4866a191, 0x0⟩,
    ⟨23, 17, 0x7fdfffe, 0x7ffff5a5405a50051010013a5a452911, 0x0⟩ ]

theorem checked6 : Ready (build table) part6 :=
  ready (by decide +kernel)

def part7 : List Task :=
  [ ⟨23, 1, 0x7fffffc, 0x7fffd104a115451e800510284d56a119, 0x0⟩ ]

theorem checked7 : Ready (build table) part7 :=
  ready (by decide +kernel)

theorem closed : NoChain table 27 :=
  finish_roots
    (Ready.join
    (Ready.join
    (Ready.join checked0 checked1)
    (Ready.join checked2 checked3))
    (Ready.join
    (Ready.join checked4 checked5)
    (Ready.join checked6 checked7))) (by decide +kernel)

end RankCompetition.NR01.Gale.Run27
