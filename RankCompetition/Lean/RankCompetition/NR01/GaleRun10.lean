module

public import RankCompetition.NR01.GaleForest
public import RankCompetition.NR01.GaleRaw

/-!
Elimination for support list 10 with 27 entries.
The bits of q describe the tests. They are checked separately
against the signs and the roster. No computation outside the kernel
is used to prove that every branch closes.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
noncomputable section

namespace RankCompetition.NR01.Gale.Run10

def q : ℕ :=
  0x7fc00000001a284284101401401001401001000000251481482028028020028020020000003fe000002492112104210210040210040040000018612212081201200801200800800000001ff00011450450410a00a00100a00100100000228a08a0820500500200500200200070381c0000054054054040a00a00400a00400400000a80a80a80805005008005008008000e070380000015a800158048048010048010010000002a54002a4084084020084020020001c0e070000000015aaa4014014004014004004000000002a5558028028008028008008049249247ffc0000000001554002a54002a5400100000000000002aa80015a80015a800202492492000000000000000015555a8000002a567ffc0000000000002aaaa540000015a9012492497ffc00000000000000000015555a95a900000000000000000000002aaaa56a56

def table := tape (catalogue 10) q

def part0 : List Task :=
  [ ⟨23, 9, 0x7fffdfe, 0x104102b5551501500001728a54a54, 0x0⟩,
    ⟨23, 10, 0x7fffbfc, 0x7ffd04102b5551501728a55500001509, 0x0⟩,
    ⟨23, 6, 0x7ffff3c, 0x7ffc28008a5d585505782545782557dd, 0x0⟩ ]

theorem checked0 : Ready (build table) part0 :=
  ready (by decide +kernel)

def part1 : List Task :=
  [ ⟨23, 3, 0x7fffff6, 0xa54a55745045040005ac254254, 0x0⟩,
    ⟨24, 2, 0x7fffff8, 0x0, 0x0⟩,
    ⟨23, 9, 0x7fff9fc, 0x7ffd04102b5551501728a55728a55f5d, 0x0⟩ ]

theorem checked1 : Ready (build table) part1 :=
  ready (by decide +kernel)

def part2 : List Task :=
  [ ⟨23, 1, 0x7fffffc, 0x7ffc00000a555050052825452825575d, 0x0⟩,
    ⟨23, 19, 0x7f7fffc, 0x7ffe51401e5550502d2a254500001509, 0x0⟩,
    ⟨23, 21, 0x7dbfff6, 0x251e55e5774504504002dae256254, 0x0⟩,
    ⟨23, 12, 0x7ffedf6, 0x106b56b55f55055040017aca54a54, 0x0⟩,
    ⟨23, 11, 0x7fff5fa, 0x104102b5551729501509729f5ca56, 0x0⟩,
    ⟨23, 10, 0x7fff9fc, 0x7ffd04102b5551501728a55728a55f5d, 0x0⟩ ]

theorem checked2 : Ready (build table) part2 :=
  ready (by decide +kernel)

def part3 : List Task :=
  [ ⟨23, 18, 0x7fbfffe, 0x251401e5550500500002d2a256254, 0x0⟩,
    ⟨23, 2, 0x7fffff8, 0x7ffc00000a555052852975c501509509, 0x0⟩,
    ⟨23, 7, 0x7ffff7c, 0x7ffc28008a5d58550578254550001589, 0x0⟩,
    ⟨23, 7, 0x7ffff3c, 0x7ffc28008a5d585505782545782557dd, 0x0⟩ ]

theorem checked3 : Ready (build table) part3 :=
  ready (by decide +kernel)

def part4 : List Task :=
  [ ⟨23, 6, 0x7ffffbe, 0x28008a5d58550550000578254254, 0x0⟩,
    ⟨23, 4, 0x7ffffec, 0x7ffc00a54a55745045ac254504001529, 0x0⟩,
    ⟨23, 4, 0x7ffffe4, 0x7ffc00a54a55745045ac2545ac25577d, 0x0⟩,
    ⟨23, 24, 0x6fbffbe, 0x279489edd58550550002d7a256254, 0x0⟩,
    ⟨23, 20, 0x7ebfffa, 0x251401e5552d2850150ad2b75e256, 0x0⟩,
    ⟨23, 19, 0x7f3fffc, 0x7ffe51401e5550502d2a256d2a25775d, 0x0⟩,
    ⟨23, 18, 0x7f3fffc, 0x7ffe51401e5550502d2a256d2a25775d, 0x0⟩,
    ⟨23, 15, 0x7ff7dbe, 0x1ac12ab7d59551550001778a54a54, 0x0⟩,
    ⟨23, 8, 0x7fffeba, 0x28008a5d585785515885797dc256, 0x0⟩,
    ⟨23, 5, 0x7ffffd2, 0xa54a55745ac5055285ad77c256, 0x0⟩,
    ⟨23, 3, 0x7ffffe4, 0x7ffc00a54a55745045ac2545ac25577d, 0x0⟩ ]

theorem checked4 : Ready (build table) part4 :=
  ready (by decide +kernel)

def part5 : List Task :=
  [ ⟨23, 2, 0x7fffffa, 0xa555052850150852975c256, 0x0⟩ ]

theorem checked5 : Ready (build table) part5 :=
  ready (by decide +kernel)

theorem closed : NoChain table 27 :=
  finish_roots
    (Ready.join
    (Ready.join
    (Ready.join checked0 checked1)
    (Ready.join checked2 checked3))
    (Ready.join checked4 checked5)) (by decide +kernel)

end RankCompetition.NR01.Gale.Run10
