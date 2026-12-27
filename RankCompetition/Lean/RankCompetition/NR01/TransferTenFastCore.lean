module

public import RankCompetition.NR01.TransferTenFast

/-! A row is written as thirty nine-bit active sets. Every
parallel test uses one bit of each 32-bit field. -/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Fast

def labels : List ℕ := (List.range 9).map (fun i => 2^i)
def ids := List.range 30
def core (p i : ℕ) := (p >>> (9*i)) % 512
def sub (a b : ℕ) := a &&& b == a
def faces (p d : ℕ) := ids.filter fun i => sub d (core p i)
def aside (s d : ℕ) := s ^^^ d
def live (p i : ℕ) := labels.filter fun d => sub d (core p i)
def pairs (p i : ℕ) := (live p i).flatMap fun a =>
  ((live p i).filter fun b => decide (a < b)).map fun b => a ||| b

def linked (p i j : ℕ) : Bool :=
  (0x10116011616680116166816686880011616681668688016686880688080000116166816686880166868806880800016686880688080006880800080000000 : ℕ).testBit ((core p i &&& core p j) ^^^ 511)

def around (p i : ℕ) := ids.filter (linked p i)

def someIn (I : List ℕ) (f : ℕ → ℕ) :=
  I.foldr (fun i a => f i ||| a) 0

def every (x : Layer) (I : List ℕ) (f : ℕ → ℕ) :=
  I.foldr (fun i a => f i &&& a) (full x)

def plus (I : List ℕ) (f : ℕ → ℕ) :=
  I.foldr (fun i a => f i + a) 0

def below (x : Layer) (v k : ℕ) : ℕ :=
  (v + (8-k)*full x) >>> 3 &&& full x

def few (x : Layer) (v k : ℕ) := neg x (below x v k)

def seen (p : ℕ) (x : Layer) (d : ℕ) := someIn (faces p d) (plane x)
def degree (p : ℕ) (x : Layer) (i : ℕ) := plus (around p i) (plane x)
def closed (p : ℕ) (x : Layer) (i : ℕ) :=
  someIn (pairs p i) fun d => every x (faces p (aside (core p i) d)) (plane x)

def tip (p : ℕ) (x : Layer) (i : ℕ) :=
  let d := degree p x i
  plane x i &&& (few x d 2 ||| (few x d 3 &&& closed p x i))

def above (i : ℕ) := ids.filter (fun j => decide (i < j))

def later (p : ℕ) (x : Layer) (i : ℕ) :=
  someIn (above i) fun j =>
    if linked p i j then plane x j &&& few x (degree p x j) 1 else tip p x j

def newly (p : ℕ) (x : Layer) (i d : ℕ) :=
  let T := aside (core p i) d
  someIn ((faces p T).filter fun j => decide (i < j)) fun j =>
    plane x j &&& few x (degree p x j) (if linked p i j then 2 else 3)

def prior (p : ℕ) (x : Layer) (i d : ℕ) :=
  seen p x (aside (core p i) d)

def single (p : ℕ) (x : Layer) (i : ℕ) :=
  someIn (live p i) fun d => prior p x i d &&& neg x (seen p x d)

def dual (p : ℕ) (x : Layer) (i : ℕ) :=
  someIn (pairs p i) fun d =>
    let a := 2^(Nat.log2 d)
    let b := d ^^^ a
    prior p x i a &&& prior p x i b &&& neg x (seen p x d ||| newly p x i d)

def countLabels (p : ℕ) (x : Layer) := plus labels (seen p x)
def equalCount (x : Layer) (v k : ℕ) : ℕ :=
  ((v + (16-k)*full x) >>> 4 &&& full x) &&&
    neg x ((v + (15-k)*full x) >>> 4 &&& full x)

def how (p : ℕ) (x : Layer) (k : ℕ) := equalCount x (countLabels p x) k

def allowed (p : ℕ) (x : Layer) (k d : ℕ) : ℕ :=
  someIn (List.range 10) fun c =>
    if ((d == 1 && c < 8) || (d == 1 && c == 8 && k < 9) ||
        (d == 2 && c ≤ 8 && k+5 ≤ c+6) || (d == 2 && c == 9 && k < 9))
    then how p x c else 0

def ready (p : ℕ) (x : Layer) (k i : ℕ) :=
  let first := single p x i &&& allowed p x k 1
  let second := dual p x i &&& allowed p x k 2
  (first ||| second) &&& neg x (later p x i)

def tag (p : ℕ) (x : Layer) (i : ℕ) :=
  tip p x i &&& neg x (someIn (above i) (tip p x))

def test (p k : ℕ) (a b : Layer) (i : ℕ) : Bool :=
  link a b (ready p a k i) (tag p b i) i

end RankCompetition.NR01.Odd.Ten.Fast
