module

public import RankCompetition.NR01.TransferTenFastCore
public import RankCompetition.NR01.TransferTenCandidates

/-! Read a candidate stream in low-field order. Across
all selected masks at one depth, test the total number
of active sets using any one of the original labels. -/

@[expose] public section
set_option autoImplicit false

namespace RankCompetition.NR01.Odd.Ten.Fast

def chunk (c : ℕ × ℕ) (x : Layer) : Layer :=
  ⟨c.1+x.size,c.2 % 2^(32*c.1) + (x.word <<< (32*c.1))⟩

def stream (p F : ℕ) : Layer := (blocks p F).foldr chunk ⟨0,0⟩

def rise (x : Layer) (a j k : ℕ) :=
  ((a + (2^j-k)*full x) >>> j) &&& full x

def exactly (x : Layer) (a j k : ℕ) :=
  rise x a j k &&& neg x (rise x a j (k+1))

def rankAt (x : Layer) (k : ℕ) := exactly x (plus ids (plane x)) 5 k

def four : List ℕ :=
  (List.range 512).filter fun d => (0x10116011616680116166816686880011616681668688016686880688080000116166816686880166868806880800016686880688080006880800080000000 : ℕ).testBit (d ^^^ 511)

def rimFlag (p : ℕ) (x : Layer) (d : ℕ) :=
  exactly x (plus (faces p d) (plane x)) 5 1

def freq (p : ℕ) (x : Layer) (l : ℕ) :=
  plus (faces p l) (fun i => neg x (plane x i)) +
  plus (four.filter (sub l)) (rimFlag p x)

def keep42 (p : ℕ) (x : Layer) (k : ℕ) :=
  how p x 9 &&& every x labels (fun l => rise x (freq p x l) 10 (12+k))

def send (a b : Layer) (v k : ℕ) : Bool :=
  equal (compress a v) (compress b (rankAt b k))

def forty (p r : ℕ) (x : Layer) (k : ℕ) : Bool :=
  send x (stream p 40) (how r x 8) k

def fortyTwo (p r : ℕ) (x : Layer) (k : ℕ) : Bool :=
  send x (stream p 42) (keep42 r x k) k

end RankCompetition.NR01.Odd.Ten.Fast
