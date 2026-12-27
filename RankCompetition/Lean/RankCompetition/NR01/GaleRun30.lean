module

public import RankCompetition.NR01.GaleForest
public import RankCompetition.NR01.GaleRaw

/-!
Elimination for support list 30 with 27 entries.
The bits of q describe the tests. They are checked separately
against the signs and the roster. No computation outside the kernel
is used to prove that every branch closes.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
noncomputable section

namespace RankCompetition.NR01.Gale.Run30

def q : ℕ :=
  0x7fc000000000641908410019084020410010000000009826048200260480108200200000783f000000004190401842104010001842040200000082608024812080200024810801004038f80000001904129010041204089010010000000026082160200821080460200200000720e7000000904190040481900100040480408000006082600808426002000808408040240686c000000640050264000500420264001000000009800a0198000a0081019800200000d41ce000000026650001400066400001400427ffff00199a0002800099800002800810128151a00000000000659940000015000026640000000000009a668000002a0000199800000b0337ffff000000000026659995000000015000000000000000199a666a00000002a009402857ffff000000000000000000659959995000000000000000000000009a66a666a

def table := tape (catalogue 30) q

def part0 : List Task :=
  [ ⟨24, 1, 0x7fffffc, 0x0, 0x0⟩,
    ⟨23, 26, 0x37f7ffe, 0x96640564013d956454f6652647a, 0x0⟩,
    ⟨23, 3, 0x7fffff0, 0x7ffff01111a1156911a55eb1156957eb, 0x0⟩,
    ⟨23, 25, 0x57fdffe, 0x9964040591359e645197d52467a, 0x0⟩,
    ⟨23, 24, 0x67feffe, 0x90640496453594647a96453d57a, 0x0⟩,
    ⟨23, 22, 0x7afffde, 0x5986440118575e46519b5c6466e, 0x0⟩,
    ⟨23, 21, 0x7cfffee, 0x5006449a445754467a9a4475d6e, 0x0⟩,
    ⟨23, 19, 0x7f3fffc, 0x7ffff10151492469514d57a9246b55eb, 0x0⟩,
    ⟨23, 17, 0x7fd7dfe, 0x664061640159f166447c654647e, 0x0⟩,
    ⟨23, 16, 0x7fe7f7e, 0x7ffff065991640119917d4474678647b, 0x0⟩,
    ⟨23, 14, 0x7ff9ffa, 0x7ffff01519a0591119a75c115d78467b, 0x0⟩,
    ⟨23, 11, 0x7fff5de, 0x6580614118597b4645597c4666e, 0x0⟩,
    ⟨23, 10, 0x7fff9ee, 0x64006158645971466e586457d6e, 0x0⟩,
    ⟨23, 8, 0x7fffe7c, 0x7ffff041911506699115d6e5066975eb, 0x0⟩,
    ⟨23, 6, 0x7ffff9a, 0x7ffff41915a0118515a57c1195ec466f, 0x0⟩ ]

theorem checked0 : Ready (build table) part0 :=
  ready (by decide +kernel)

def part1 : List Task :=
  [ ⟨23, 18, 0x7fbfffe, 0x7ffff10151400001514d5509246a446b, 0x0⟩,
    ⟨24, 2, 0x7fffff8, 0x0, 0x0⟩ ]

theorem checked1 : Ready (build table) part1 :=
  ready (by decide +kernel)

def part2 : List Task :=
  [ ⟨23, 12, 0x7ffeffe, 0x400014451190646a14451d57a, 0x0⟩ ]

theorem checked2 : Ready (build table) part2 :=
  ready (by decide +kernel)

def part3 : List Task :=
  [ ⟨23, 20, 0x7effffe, 0x5006440000575446509a446446e, 0x0⟩,
    ⟨23, 9, 0x7fffdfe, 0x64006140005971464458644646e, 0x0⟩ ]

theorem checked3 : Ready (build table) part3 :=
  ready (by decide +kernel)

def part4 : List Task :=
  [ ⟨23, 4, 0x7ffffee, 0x40004018445150466a184455d6e, 0x0⟩,
    ⟨23, 5, 0x7ffffde, 0x4180400118515a4641195c4466e, 0x0⟩ ]

theorem checked4 : Ready (build table) part4 :=
  ready (by decide +kernel)

def part5 : List Task :=
  [ ⟨23, 13, 0x7ffdffe, 0x140000591119a644115d50467a, 0x0⟩,
    ⟨23, 23, 0x77ffffe, 0x90640404013594645096452447a, 0x0⟩ ]

theorem checked5 : Ready (build table) part5 :=
  ready (by decide +kernel)

def part6 : List Task :=
  [ ⟨23, 7, 0x7ffff7e, 0x7ffff041911400019115d4450668646b, 0x0⟩,
    ⟨23, 15, 0x7ff7ffe, 0x6400164011991644474650647a, 0x0⟩ ]

theorem checked6 : Ready (build table) part6 :=
  ready (by decide +kernel)

def part7 : List Task :=
  [ ⟨23, 2, 0x7fffffa, 0x7ffff01111a0110111a55c111568466b, 0x0⟩,
    ⟨23, 1, 0x7fffffc, 0x7ffff00111010469110556a1046955eb, 0x0⟩ ]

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

end RankCompetition.NR01.Gale.Run30
