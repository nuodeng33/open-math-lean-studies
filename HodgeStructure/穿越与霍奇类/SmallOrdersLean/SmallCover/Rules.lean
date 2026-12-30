import Init

namespace SmallCover

abbrev Row := Nat × Nat × Nat × Nat × Nat
abbrev Step := Nat × Nat × Nat × Nat

def table (n a b c : Nat) : Row := (n,a,b,c,n-(a+b+c)%n)

def valid (r : Row) : Bool :=
  let (n,a,b,c,d) := r
  0 < a && a ≤ b && b ≤ c && c ≤ d && d < n &&
  n.gcd (a.gcd (b.gcd c)) == 1

def entries (r : Row) : List Nat := [r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2]

def same (r s : Row) : Bool :=
  r.1 == s.1 && (entries r).all fun i => (entries r).count i == (entries s).count i

def ok (m d b : Nat) : Bool :=
  4 ≤ m && m%2 == 0 && d < m && b < m && d.gcd m == 1 &&
  b%(m/2) != 0 && (d+b)%m != 0

def sideX (m d b : Nat) : Row :=
  let g := if (d+b)%2 == 0 then 2 else 1
  let a := ((d+b)%m)/g
  (m/g,a,a,((2*m-2*d)%m)/g,((2*m-2*b)%m)/g)

def sideZ (m d b : Nat) : Row :=
  (m,(m/2+d)%m,b,(m-d)%m,(m+m/2-b)%m)

def permitted (r : Row) (step : Step) : Bool :=
  let (kind,m,d,b) := step
  if kind == 0 then true else
  ok m d b &&
  if kind == 1 then same r (sideX m d b)
  else if kind == 2 then same r (sideZ m d b)
  else kind == 3 && same r (sideX m d b) && ok m d ((m+m/2-b)%m)

def moved (r : Row) (step : Step) : Row :=
  let (kind,m,d,b) := step
  if kind == 0 then r
  else if kind == 1 then sideZ m d b
  else if kind == 2 then sideX m d b
  else sideX m d ((m+m/2-b)%m)

def axis (n : Nat) : Nat :=
  if n == 5 || n == 10 || n == 15 || n == 20 then 120
  else if n == 7 || n == 14 then 28
  else if n == 8 || n == 16 then 32
  else if n == 9 || n == 18 then 36
  else if n == 12 then 24
  else 0

def tests (L : Nat) : List Nat :=
  (List.range (L/2)).filter (fun t => t.gcd L == 1)

def value (r : Row) (t : Nat) : Nat :=
  let (n,a,b,c,d) := r
  (a*t%n+b*t%n+c*t%n+d*t%n)/n

def profile (L : Nat) (r : Row) : List Nat := (tests L).map (value r)

def key (s : List Nat) : Nat :=
  s.foldr (fun x y => if x == 2 then 2*y else 2*y+1) 0

def active (s : List Nat) : Bool :=
  s.any (· == 2) && s.any (· != 2)

def opposite (s : List Nat) : List Nat := s.map (fun x => 4-x)

def matchTarget (s t : List Nat) : Bool := s == t || opposite s == t

end SmallCover
