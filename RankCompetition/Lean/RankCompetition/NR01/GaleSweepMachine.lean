module

public import Mathlib.Data.Nat.Notation

/-!
The finite search uses only natural number operations. It checks a possible closing edge separately before it extends the current path. Every retained complete word must occur in the supplied list.
-/

@[expose] public section
set_option autoImplicit false

namespace RankCompetition.NR01.Gale.Sweep.Raw

structure Deck where
  size : ℕ
  tiles : ℕ
  arcs : ℕ
  cols : ℕ

structure Exception where
  length : ℕ
  word : ℕ
  hint : ℕ

structure Plan where
  deck : Deck
  ends : List Exception

structure State where
  start : ℕ
  last : ℕ
  live : ℕ
  one : ℕ
  two : ℕ
  three : ℕ
  word : ℕ

def tile (d : Deck) (i : ℕ) : ℕ := (d.tiles >>> (9*i)) % 512
def line (d : Deck) (i : ℕ) := d.arcs >>> (389*(5*i))
def arc (l k : ℕ) := (l >>> (389*k)) % 2^389
def dst (f : ℕ) := f % 32
def pos (f : ℕ) := (f >>> 5) % 2^192
def neg (f : ℕ) := (f >>> 197) % 2^192
def dual (d : Deck) (i j : ℕ) := (tile d i ||| tile d j) ^^^ 511
def put (q a m : ℕ) := q + (a <<< (9*m))
def write (d : Deck) (q i j t : ℕ) :=
  put (put q (dual d i j) (2*t+1)) (tile d j) (2*t+2)

def bits (n : ℕ) := ((1 <<< (196*n))-1) / ((1 <<< 196)-1)
def bank := bits 32
def drop (x i : ℕ) := x &&& (bank ^^^ (1 <<< (196*i)))
def isFree (x i : ℕ) := x.testBit (196*i)
def clear (y : ℕ) := (((y + bank * (2^195-1)) >>> 195) ^^^ bank) &&& bank

def slide (x : ℕ) : ℕ → ℕ
  | 0 => x
  | k+1 => let y := slide x k
           y + (y >>> (196 * 2^k))

def count (x : ℕ) := slide (x &&& bank) 5 % 64

def stay (d : Deck) (s : State) (f : ℕ) :=
  drop s.live (dst f) &&& clear (bank * (s.two &&& pos f) &&& d.cols)

def step (d : Deck) (s : State) (t f : ℕ) : State :=
  ⟨s.start,dst f,stay d s f,s.one ||| pos f,s.two ||| (s.one &&& neg f),
    s.three ||| (s.two &&& pos f),write d s.word s.last (dst f) t⟩

def check (p : Plan) (s : State) (t : ℕ) : Bool :=
  decide (t < 24) ||
    let l := line p.deck s.last
    let shut := fun k =>
      let f := arc l k
      dst f != s.start || (s.three &&& neg f) != 0
    (shut 0 && shut 1 && shut 2 && shut 3 && shut 4) ||
      p.ends.any fun a => a.length == t+1 &&
        a.word == put s.word (dual p.deck s.last s.start) (2*t+1)

def tryStep (d : Deck) (t : ℕ) (s : State) (next : State → Bool) (f : ℕ) : Bool :=
  !(isFree s.live (dst f)) || (s.three &&& neg f) != 0 ||
    decide (count (stay d s f) < 23-t) || next (step d s t f)

def five (g : ℕ → Bool) := g 0 && g 1 && g 2 && g 3 && g 4

def expand (p : Plan) (t : ℕ) (s : State) (next : State → Bool) : Bool :=
  check p s t && five (fun k => tryStep p.deck t s next (arc (line p.deck s.last) k))

def run (p : Plan) : ℕ → State → Bool
  | 0, _ => false
  | h+1, s => expand p (29-h) s (run p h)

end RankCompetition.NR01.Gale.Sweep.Raw
