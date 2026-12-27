module

public import RankCompetition.NR01.CapStripRaw

/-!
Bit masks for four-center packets and for pairs of three-center packets in the 42-vertex case. Rows in the joint mask represent possible second hidden positions.
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Verify

def tally (m : ℕ) : ℕ → List ℕ → ℕ
  | 0, _ => m
  | _+1, [] => 0
  | k+1, x::xs => (x &&& tally m k xs) ||| tally m (k+1) xs

def exactMask (m k : ℕ) (xs : List ℕ) := minus (tally m k xs) (tally m (k+1) xs)

def weight (m : ℕ) (get : ℕ → ℕ) (u k : ℕ) :=
  if u < 1024 && (keys u).length == 6 then
    exactMask m k ((keys u).map fun j => get (u ^^^ 2^j))
  else 0

def meets (m : ℕ) (get : ℕ → ℕ) (u v : ℕ) : ℕ :=
  if u != v && (keys (u &&& v)).length == 5 then
    weight m get u 3 &&& weight m get v 3 &&& get (u &&& v)
  else 0

def allNames (p : ℕ) :=
  (List.range 30).flatMap fun i =>
    let x := core p i
    x::(keys x).map (fun j => 512 ||| (x ^^^ 2^j))

def packedNames (names : List ℕ) :=
  anyBit names fun a => 2^a

def namesFit (p : ℕ) (names : List ℕ) :=
  let domainBits := packedNames names
  names.length ≤ 128 && (allNames p).all fun x => domainBits.testBit x

def marked (names : List ℕ) (g : ℕ → Bool) :=
  names.foldr (fun c b => (b <<< 1) ||| (if g c then 1 else 0)) 0

def avoids (names : List ℕ) (u : ℕ) (k : ℕ) :=
  marked names (fun x => decide ((keys (x &&& u)).length < k))

def distant (names : List ℕ) (u : ℕ) := avoids names u 4
def exterior (names : List ℕ) (u : ℕ) := avoids names u 5

def quad (names : List ℕ) (m : ℕ) (get : ℕ → ℕ) (u : ℕ) :=
  let x := distant names u
  let y := exterior names u
  let z := weight m get u 4
  [makeEvent x y z, makeEvent y x z]

def clash (names : List ℕ) (m : ℕ) (get : ℕ → ℕ) (u v : ℕ) :=
  let x := distant names u &&& distant names v
  makeEvent x x (meets m get u v)

end RankCompetition.NR01.Odd.Ten.Verify
