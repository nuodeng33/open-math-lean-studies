module

public import RankCompetition.NR01.TransferNineMovesData

/-!
Operations used by the forty-vertex exclusion, kept separate from
the geometric proofs to reduce memory during kernel computation.
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Verify
open Nine

variable {α : Type _}

/-- One bit in each of the first m words. -/
def rail : ℕ → ℕ
  | 0 => 0
  | m+1 => (rail m <<< 32) ||| 1

abbrev Chunk := ℕ × ℕ

def words (b : Chunk) :=
  (List.range b.1).map fun i => (b.2 >>> (32*i)) % 2^32

def lanes (f : Chunk → ℕ) : List Chunk → ℕ
  | [] => 0
  | b :: bs => (f b &&& rail b.1) ||| (lanes f bs <<< 1)

def full (bs : List Chunk) := lanes (fun b => rail b.1) bs

def plane (bs : List Chunk) (i : ℕ) := lanes (fun b => b.2 >>> i) bs

def anyBit (s : List α) (f : α → ℕ) : ℕ :=
  s.foldr (fun i a => f i ||| a) 0

def allBit (s : List α) (f : α → ℕ) (u : ℕ) : ℕ :=
  s.foldr (fun i a => f i &&& a) u

def minus (u a : ℕ) := u ^^^ (u &&& a)

def core (p i : ℕ) := minus (2^9-1) (tile p i)

def originals (p : ℕ) (bs : List Chunk) (c : ℕ) : ℕ :=
  anyBit ((List.range 30).filter fun i => core p i == c)
    (fun i => minus (full bs) (plane bs i))

def containing (p r : ℕ) : List ℕ :=
  (List.range 30).filter fun i => (r &&& core p i) == r

def boundary (p : ℕ) (bs : List Chunk) (r : ℕ) : ℕ :=
  let s := containing p r
  anyBit s fun i => plane bs i &&&
    allBit (s.filter fun k => core p k != core p i)
      (fun k => minus (full bs) (plane bs k)) (full bs)

def see (p : ℕ) (bs : List Chunk) (x : ℕ) : ℕ :=
  if x < 512 then originals p bs x else boundary p bs (x%512)

def keys (x : ℕ) : List ℕ := (List.range 10).filter fun i => x.testBit i

def layer (p : ℕ) (bs : List Chunk) (u l : ℕ) :=
  allBit (keys u) (fun i =>
    let d := see p bs (u ^^^ 2^i)
    if l.testBit i then d else minus (full bs) d) (full bs)

def together (p : ℕ) (bs : List Chunk) (u l k : ℕ) :=
  anyBit (keys (minus 1023 u)) fun e =>
    allBit (keys l) (fun i => see p bs (((u ^^^ 2^i) ^^^ 2^k) ||| 2^e)) (full bs)

/-- A count of two or more, applied independently on each rail. -/
def twice (xs : List ℕ) (f : ℕ → ℕ) :=
  anyBit xs fun i => f i &&& anyBit (xs.filter fun j => j != i) f

def denied (p : ℕ) (bs : List Chunk) (u l : ℕ) :=
  let v := layer p bs u l
  if (keys l).length == 4 then v else
    minus v (twice (keys (minus u l)) (together p bs u l))

def proper (u l : ℕ) : Bool :=
  u < 1024 && l < 1024 && (keys u).length == 6 && (u &&& l) == l

def claims (p : ℕ) (bs : List Chunk) (u l : ℕ) : ℕ :=
  if proper u l && ((keys l).length == 3 || (keys l).length == 4)
  then denied p bs u l else 0

/-- Fast disjointness bound. At intersections of size three and larger
the verifier also allows a direct check of all possible hidden five-sets. -/
def safe (p : ℕ) (bs : List Chunk) (u v : ℕ) : ℕ :=
  if (keys (u &&& v)).length ≤ 2 then full bs
  else
    let s := (List.range 1024).filter (fun z => (keys z).length == 5 &&
      4 ≤ (keys (z &&& u)).length && 4 ≤ (keys (z &&& v)).length)
    minus (full bs) (anyBit s (see p bs))

def joint (p : ℕ) (bs : List Chunk) (u l v g : ℕ) :=
  claims p bs u l &&& claims p bs v g &&& safe p bs u v

def found (u l v g : ℕ) : Bool :=
  (keys l).any fun i => (keys g).any fun j => (u ^^^ 2^i) == (v ^^^ 2^j)

def conflict (p : ℕ) (bs : List Chunk) (u l v g : ℕ) : ℕ :=
  if proper u l then
    if (keys l).length == 4 then layer p bs u l
    else if proper v g && u != v && (keys l).length == 3 && (keys g).length == 3 &&
      found u l v g then layer p bs u l &&& layer p bs v g else 0
  else 0

def claim (f : ℕ → ℕ → ℕ → ℕ → ℕ) (q : ℕ) :=
  f (q%1024) ((q >>> 10)%1024) ((q >>> 20)%1024) ((q >>> 30)%1024)

def check40 (p : ℕ) (bs : List Chunk) (proofs : List ℕ) :=
  (bs.length ≤ 32) && (anyBit proofs (claim (conflict p bs)) &&& full bs) == full bs

def check39 (p : ℕ) (bs : List Chunk) (proofs : List ℕ) :=
  (bs.length ≤ 32) && (anyBit proofs (claim (joint p bs)) &&& full bs) == full bs

end RankCompetition.NR01.Odd.Ten.Verify
