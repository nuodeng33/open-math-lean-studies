module

public import RankCompetition.NR01.GaleTenColumns

/-!
# Integer weights for obstructions at order 39
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Verify.Triples

open Forty.Check (mass)

/-- The cuts are packed in fields of 32 bits. -/
def dots (n : ℕ) := ((1 <<< (32*n))-1) / 4294967295

def merge (x y : Chunk) : Chunk :=
  (x.1 + y.1, (x.2 % (1 <<< (32*x.1))) ||| (y.2 <<< (32*x.1)))

def sheet (xs : List Chunk) := xs.foldr merge (0,0)

def steer (d x : ℕ) := (d >>> (10*x)) % 1024

def lights (m cuts a : ℕ) :=
  if a = 0 then 0 else
    ((cuts >>> (a % 32)) ^^^ (if a / 32 = 31 then m else cuts >>> (a / 32))) &&& m

def grab (m cuts d x : ℕ) := lights m cuts (steer d x)

def eventBits (m : ℕ) (f : ℕ → ℕ) (u l : ℕ) :=
  allBit (keys u) (fun j =>
    let z := f (u ^^^ (1 <<< j))
    if l.testBit j then z else minus m z) m

def jointExit (m : ℕ) (f : ℕ → ℕ) (u l k : ℕ) :=
  anyBit (keys (minus 1023 u)) fun e =>
    allBit (keys l) (fun i => f (((u ^^^ (1 <<< i)) ^^^ (1 <<< k)) ||| (1 <<< e))) m

def fires (m : ℕ) (f : ℕ → ℕ) (u l : ℕ) :=
  if proper u l && ((keys l).length == 3 || (keys l).length == 4) then
    let z := eventBits m f u l
    if (keys l).length == 4 then z else
      minus z (twice (keys (minus u l)) (jointExit m f u l))
  else 0

def tag (m : ℕ) (ink : List ℕ) (c : ℕ) :=
  ((ink[c/8]?.getD 0) >>> (4*(c%8))) &&& (m * 15)

def price (u l x : ℕ) (quad : Bool) : ℕ :=
  if (x &&& u) == x then (if quad then 2 else 1)
  else if mass (x &&& u) == 4 && (l &&& x) != l then 1 else 0

structure Charge where
  u : ℕ
  l : ℕ
  quad : Bool
  val : ℕ

def pay (e : Charge) (x : ℕ) : ℕ := price e.u e.l x e.quad * e.val
def ask (e : Charge) : ℕ := if e.quad then 2*e.val else e.val

def build (m : ℕ) (f : ℕ → ℕ) (ink : List ℕ) (id : ℕ) : Charge :=
  let u := id % 1024
  let l := (id >>> 10) % 1024
  let z := tag m ink (id >>> 20) &&& (fires m f u l * 15)
  ⟨u,l,(keys l).length == 4,z⟩

def addAll (es : List Charge) (g : Charge → ℕ) :=
  es.foldr (fun e b => g e + b) 0

def beats (m d s : ℕ) :=
  ((d + ((3*s) ^^^ (m * 2147483647))) >>> 31) &&& m

def carries (m : ℕ) (f : ℕ → ℕ) (ns : List ℕ) (es : List Charge) :=
  let d := addAll es ask
  allBit ns (fun x => minus m (f x) ||| beats m d (addAll es fun e => pay e x)) m

def funded (sh : Chunk) (d : ℕ) (ns ink ids : List ℕ) (reserve : ℕ) : Bool :=
  let m := dots sh.1
  let f := grab m sh.2 d
  let es := ids.map (build m f ink)
  decide (ids.length ≤ 1024) && ((carries m f ns es ||| reserve) &&& m) == m

end RankCompetition.NR01.Odd.Ten.Verify.Triples
