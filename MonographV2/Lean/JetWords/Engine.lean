import JetWords.Numeric
import DyadicGraph

namespace JetWords
open ChapterSixVolume

structure Input where
  center : ℤ
  coeff : Array ℤ
  deriving Inhabited

def Input.atIndex (x : Input) (i : ℕ) : ℤ := x.coeff.getD i 0

def Input.pack (x : Input) (m : Layout) (i : ℕ) : Packed :=
  let js := List.range m.n
  initial m i x.center
    (js.map (fun j => x.atIndex j * singleton j)).sum
    (js.map (fun j => x.atIndex j * singleton (m.n*j))).sum
    (js.map (fun j => |x.atIndex j|)).sum

/-- The most recent result is at the head of the list. Every instruction
has a separate error coordinate, even when that coordinate is unused. -/
structure State where
  count : ℕ
  store : List Packed
  ok : Bool

def State.atIndex (s : State) (i : ℕ) : Packed :=
  s.store.getD (s.count-(i+1)) default

def start : State := ⟨0,[],true⟩

def opValue (m : Layout) (data : Array Input) (s : State) : GraphOp → Packed
  | .input j => (data.getD j default).pack m s.count
  | .const a b => initial m s.count ((a*scale)/b) 0 0 0
  | .add j k => plus m (s.atIndex j) (s.atIndex k)
  | .sub j k => minus m (s.atIndex j) (s.atIndex k)
  | .mul j k => times m s.count (s.atIndex j) (s.atIndex k)

def validOp (n : ℕ) : GraphOp → Bool
  | .input _ => true
  | .const _ b => decide (0 < b)
  | .add i j | .sub i j | .mul i j => decide (i < n ∧ j < n)

def pushNode (m : Layout) (data : Array Input) (s : State) (op : GraphOp) : State :=
  let z := opValue m data s op
  ⟨s.count+1,z::s.store,(s.ok && validOp s.count op) && z.bounded⟩

def evaluate (m : Layout) (data : Array Input) (ops : Array GraphOp) : State :=
  ops.toList.foldl (pushNode m data) start

structure Test where
  arity : ℕ
  offset : ℕ
  matrix : Array (Array ℤ)
  denominator : ℤ
  radius : Array (ℤ × ℤ)
  guard : Bool

def Test.weight (d : Test) (i j : ℕ) : ℤ :=
  (d.matrix.getD i #[]).getD j 0

def Test.r (d : Test) (i : ℕ) := d.radius.getD i (0,0)

def Test.accumulate (d : Test) (s : State) (ends : Array ℕ) (i : ℕ) : Row :=
  (List.range d.arity).foldr (fun j r =>
    rowAdd (d.weight i j) (s.atIndex (ends.getD j 0)) r) startRow

def Test.line (d : Test) (m : Layout) (s : State) (ends : Array ℕ) (i : ℕ) : Bool :=
  checkRow m (d.accumulate s ends i) (d.offset + i)
    ((d.r i).1 * d.denominator * scale) (d.r i).2

def guardPositive (u : Packed) : Bool := decide (u.l+u.h < u.c)

def Test.success (d : Test) (m : Layout) (s : State) (ends : Array ℕ) : Bool :=
  (decide (0 < d.denominator) &&
   (List.range d.arity).all (fun j => decide (ends.getD j 0 < s.count))) &&
   ((List.range d.arity).all (d.line m s ends) &&
    (!d.guard || (decide (ends.getD d.arity 0 < s.count) &&
       guardPositive (s.atIndex (ends.getD d.arity 0)))))

def accepts (m : Layout) (data : Array Input) (ops : Array GraphOp)
    (ends : Array ℕ) (d : Test) : Bool :=
  let s := evaluate m data ops
  ((m.valid && decide (ops.size ≤ m.k)) && s.ok) && d.success m s ends

end JetWords
