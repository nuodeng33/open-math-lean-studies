module
public import PrefixSplit

@[expose] public section

/-! The stronger test uses three additional necessary conditions.
The growth test prices the largest pivot. A repeated square cannot land
strictly between the first two uncancellable orders. A parallel pair with
a missing leading square saves one symmetric-matrix coordinate. -/
namespace MF25.PrefixFreedom.Screen

def gateOK (s : Node) (a z : Nat) : Bool :=
  match s.ds with
  | x::y::u::v::_::_ =>
    !(a == y && x == 2*y && decide (y+v < z) && z != y+u && z != 2*u)
  | _ => true

def previous (s : Node) : Nat :=
  if s.ds.headD 0 == s.one.pivot then s.ds.tail.headD 0 else s.ds.headD 0

def tighter (s : Node) (k a b z r : Nat) : Bool :=
  stop s k a b z r ||
  (decide (max a s.one.head < min z s.one.pivot) && decide (0 < previous s) &&
    decide (r < 2*previous s) &&
    decide ((k-1)*(k-1)+qcap k 2 < r+s.one.before))

def finishTight (s : Node) (k L K a b z c : Nat) : Bool :=
  let hi := L+K-c
  (decide (z < L) || decide (hi < z + above z s.ds) || tighter s k a b z z) &&
  past s k a b z (max L z) hi 0 s.ds

def windowOK (m L k e x : Nat) : Bool :=
  decide (x^2 * 2^(L+e) ≤ L^2 * 2^((m-1)^2+2*k))

def lastPhase (m L h k : Nat) (s : Node) : Bool :=
  let base := value h k s.loss
  if m*m+1 < L+base then true else
    let K := m*m+1-L-base
    let floor := if oldAvailable L (L+K) s.ds then 1 else L
    walk s k K floor (L+K) (finishTight s k L K)

def powered (m L h : Nat) : Nat → Node → Bool
  | 0, _ => false
  | n+1, s =>
    let k := m-(n+1)
    if windowOK m L k s.loss (s.ds.headD 0) then
      if n == 0 then lastPhase m L h k s
      else phase m L h k s false fun t =>
        if gateOK s t.one.head t.one.pivot then powered m L h n t else true
    else true

def excludesTight (m L h : Nat) := powered m L h m initial

end MF25.PrefixFreedom.Screen
