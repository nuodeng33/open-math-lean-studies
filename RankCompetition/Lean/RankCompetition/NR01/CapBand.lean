module

public import RankCompetition.NR01.CapFeatures

/-!
Evaluate ordered pairs of possible hidden faces in parallel over one block of cuts.
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Verify

def rosterEvents (ns : List ℕ) (m : ℕ) (get : ℕ → ℕ) (ts : List ℕ) : List Event :=
  ts.flatMap fun entry =>
    let u := entry % 1024
    let v := entry >>> 10
    if v == 0 then quad ns m get u else [clash ns m get u v]

def baseGrid (get : ℕ → ℕ) (ns : List ℕ) :=
  ns.foldr (fun id a => (a <<< width) ||| trim (get id)) 0

def needed (ns : List ℕ) (get : ℕ → ℕ) (i : ℕ) :=
  let w := get (ns[i]?.getD 0)
  baseGrid get ns &&& rect w ((1 <<< i)-1)

def scanRows (ns : List ℕ) (get : ℕ → ℕ) (es : List Event) (lo n : ℕ) : Bool :=
  (List.range' lo n).all fun i =>
    let req := needed ns get i
    (testRow es i &&& req) == req

def band (ns : List ℕ) (p : ℕ) (bs : List Chunk) (ts : List ℕ)
    (extra : List Event) (lo n : ℕ) :=
  scanRows ns (see p bs) (rosterEvents ns (full bs) (see p bs) ts ++ extra) lo n

end RankCompetition.NR01.Odd.Ten.Verify
