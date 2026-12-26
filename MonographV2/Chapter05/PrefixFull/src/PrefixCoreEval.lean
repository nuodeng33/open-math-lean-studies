/-!
Pure finite part of the fourth-cut exclusion. No external data are consulted.
A list contains every pivot, decreasing from the largest down to 1 and 0.
The two most recent steps suffice for the short parallel-rank obstruction.
-/
namespace MF25.PrefixFreedom.Screen

structure Recent where
  head : Nat
  pivot : Nat
  before : Nat

structure Node where
  ds : List Nat
  bits : Nat
  loss : Nat
  one : Recent
  two : Recent

def initial : Node := ⟨[1,0],3,0,⟨0,0,0⟩,⟨0,0,0⟩⟩

def put (v : Nat) : List Nat → List Nat
  | [] => [v]
  | x::xs => if x < v then v::x::xs else x::put v xs

def push (s : Node) (a z c : Nat) : Node :=
  ⟨put z s.ds,s.bits ||| (1 <<< z),c,⟨a,z,s.loss⟩,s.one⟩

def value (h k e : Nat) := if k = 4 then max e (12-h) else e

def above (z : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => if z < x then 1 + above z xs else 0

def price (T a b z : Nat) : List Nat → Nat
  | [] => 0
  | x::xs =>
    if a+x ≤ z then 0
    else if x < b && 0 < x && !T.testBit (a+x) then 1 + price T a b z xs
    else price T a b z xs

def limit (D : List Nat) (a b : Nat) : Nat :=
  match D with
  | x::y::u::_::_::_ =>
    if a == y && b == y && x == 2*y then y+u else a+b
  | _ => a+b

def column (K a i : Nat) (f : Nat → Nat → Nat → Bool) : List Nat → Bool
  | [] => true
  | b::bs => if K < i || b == 0 then true else f a b i && column K a (i+1) f bs

def pairs (K i : Nat) (f : Nat → Nat → Nat → Bool) : List Nat → Bool
  | [] => true
  | a::as => if K < 2*i || a == 0 then true
    else column K a (2*i) f (a::as) && pairs K (i+1) f as

def repeated (s : Node) (k K a b t floor : Nat) (f : Nat → Nat → Bool) : Nat → Bool
  | 0 => true
  | z+1 =>
    if z < floor then true
    else if s.bits.testBit z then repeated s k K a b t floor f z
    else
      let gap := 3*k+2 - (z + above z s.ds)
      if K < gap then true
      else
        let c := t + max (price s.bits a b z s.ds) (price s.bits b a z s.ds)
        if K < c then true
        else f z (max c gap) && repeated s k K a b t floor f z

def walk (s : Node) (k K floor ceiling : Nat) (f : Nat → Nat → Nat → Nat → Bool) : Bool :=
  pairs K 0 (fun a b t =>
    let z := a+b
    if z < floor then true
    else if s.bits.testBit z then
      repeated s k K a b t floor (f a b) (min (limit s.ds a b) ceiling + 1)
    else if ceiling < z then true
    else
      let correction := if s.ds.headD 0 + 1 < z && !s.bits.testBit (a-1) && !s.bits.testBit (b-1)
        then 1 else 0
      let c := max t (3*k+2+correction - (z + above z s.ds))
      if K < c then true else f a b z c) s.ds

def qcap (n j : Nat) : Nat :=
  let p := min n (2*j)
  p*(p+1)/2+(n-p)*p

def parallel (k j r e : Nat) : Bool := decide (k*k + qcap (k+1) j + 1 < r+e)

def stop (s : Node) (k a b z r : Nat) : Bool :=
  (decide (r < s.one.pivot) && decide (a+b < s.one.pivot)) ||
  (decide (max a s.one.head < min z s.one.pivot) &&
    (parallel (k-1) 2 r s.one.before ||
      (decide (max (max a s.one.head) s.two.head < min (min z s.one.pivot) s.two.pivot) &&
        parallel (k-2) 3 r s.two.before)))

def past (s : Node) (k a b z lo hi i : Nat) : List Nat → Bool
  | [] => true
  | x::xs =>
    if x < lo then true
    else (decide (hi < x+i) || stop s k a b z x) && past s k a b z lo hi (i+1) xs

def finish (s : Node) (k L K a b z c : Nat) : Bool :=
  let hi := L+K-c
  (decide (z < L) || decide (hi < z + above z s.ds) || stop s k a b z z) &&
  past s k a b z (max L z) hi 0 s.ds

def oldAvailable (L hi : Nat) : List Nat → Bool
  | [] => false
  | x::xs => if x < L then false else decide (x ≤ hi) || oldAvailable L hi xs

def phase (m L h : Nat) (k : Nat) (s : Node) (last : Bool) (next : Node → Bool) : Bool :=
  let base := value h k s.loss
  if m*m+1 < L+base then true
  else
    let K := m*m+1-L-base
    if last then
      let floor := if oldAvailable L (L+K) s.ds then 1 else L
      walk s k K floor (L+K) (finish s k L K)
    else
      let floor := if s.ds.headD 0 * 2^(m-(k+1)) < L
        then (L-1)/2^(m-(k+1))+1 else 1
      walk s k K floor (2*s.ds.headD 0)
        (fun a _ z c => next (push s a z (base+c)))

def run (m L h : Nat) : Nat → Node → Bool
  | 0, _ => false
  | n+1, s => phase m L h (m-(n+1)) s (n==0) (run m L h n)

def excludes (m L h : Nat) := run m L h m initial

end MF25.PrefixFreedom.Screen
