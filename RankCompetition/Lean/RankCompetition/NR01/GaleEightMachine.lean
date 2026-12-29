module

public import Mathlib.Data.Nat.Notation

/-! A small arithmetic interpreter for the path tests. The board is an
untrusted cache. Separate checks compare it to the signed cut table. -/

@[expose] public section
set_option autoImplicit false

namespace RankCompetition.NR01.Gale.Small.Run

structure Board where
  row : ℕ → ℕ
  col : ℕ

structure Frame where
  last : ℕ
  live : ℕ
  seen : ℕ
  twice : ℕ
  word : ℕ

def arc (b : Board) (i j : ℕ) := b.row i >>> (288*j)
def first (a : ℕ) := a % 2^127
def second (a : ℕ) := (a >>> 128) % 2^127
def covered (a : ℕ) := (a >>> 256) % 2^32
def read (w i : ℕ) := (w >>> (5*i)) % 32

def bank (w : ℕ) := ((1 <<< (w*32))-1) / ((1 <<< w)-1)

def safe (b : Board) (s : Frame) (a : ℕ) :=
  let x := s.live &&& (covered a ^^^ (2^32-1))
  let y := bank 160 * (s.twice &&& first a) &&& b.col
  let t := (((y + bank 160 * (2^159-1)) >>> 159) ^^^ bank 160) &&& bank 160
  bank 159 * (x % 2^32) &&& bank 160 &&& t

def move (s : Frame) (j a keep : ℕ) : Frame :=
  ⟨j,(keep &&& bank 160) % (2^159-1),s.seen ||| first a,
    s.twice ||| (s.seen &&& second a),(s.word <<< 5) ||| j⟩

def scan (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0,z => z == 0
  | k+1,z => if z == 0 then true else
      let j := z.log2
      test j && scan test k (z ^^^ (1 <<< j))

def choose (b : Board) (s : Frame) (d : ℕ) (next : Frame → Bool) (j : ℕ) :=
  let a := arc b s.last j
  let v := safe b s a
  decide (v % (2^160-1) < d) || next (move s j a v)

def search (b : Board) (done : ℕ → Bool) : ℕ → Frame → Bool
  | 0, s => done s.word
  | d+1, s => scan (choose b s d (search b done d)) 32 s.live

def start (n i : ℕ) : Frame := ⟨i,(1 <<< n) - (2 <<< i),0,0,i⟩

def roots (b : Board) (n d : ℕ) (done : ℕ → Bool) :=
  (List.range (n-d)).all fun i => search b done d (start n i)

def branch (b : Board) (n d : ℕ) (done : ℕ → Bool) (r : ℕ) :=
  let s := start n (r/32)
  let j := r%32
  !(s.live.testBit j) || choose b s d (search b done d) j

def band (b : Board) (n d : ℕ) (done : ℕ → Bool) (a m : ℕ) :=
  (List.range' a m).all (branch b n d done)

end RankCompetition.NR01.Gale.Small.Run
