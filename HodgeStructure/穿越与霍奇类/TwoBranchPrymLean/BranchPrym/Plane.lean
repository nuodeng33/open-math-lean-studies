import BranchPrym.Certificate

/-! Small value checks for the marked hyperplanes and their intersection multiplicities. -/
namespace BranchPrym

structure Point where
  x : Nat
  y : Nat
  z : Nat
deriving BEq

def form (q x y z : Nat) : Nat :=
  (x^3*y+x^2*z^2+x*y^3+y^3*z+
    (q-1)*(x^2*y^2+x*y*z^2+x*z^3+y^4+y^2*z^2+y*z^3)) % q

def markP : Point := ⟨0,0,1⟩
def markQ : Point := ⟨1,1,0⟩

def pointOK (q : Nat) (w : Point) : Bool :=
    w.x < q && w.y < q && w.z < q &&
    (w.x==1 || w.x==0 && w.y==1) &&
    w != markQ && form q w.x w.y w.z == 0

def distinct : List Point → Bool
  | [] => true
  | a::t => !(t.contains a) && distinct t

def pointsOK (q : Nat) (A : List Point) : Bool :=
  distinct A && A.all (pointOK q)

def degreeFour (q : Nat) (A : List Point) (L : Line) (t : Nat) : Bool :=
  let v := fun (i : Nat) =>
    let w := A[i]?.getD markP
    (w.x*t+(q-1)*w.y)%q
  form q 1 t (L.a+L.b*t) == (L.k * v L.i * v L.j * v L.l * v L.m) % q

def powerCheck (q p root : Nat) (L : Line) : Bool :=
  (root^L.e * ((q-1)*(L.a+L.b))^((q-1)/p))%q == 1

def incidence (q : Nat) (A : List Point) (L : Line) (i : Nat) : Bool :=
  let w := A[i]?.getD markP
  (L.a*w.x+L.b*w.y)%q == w.z

def lineOK (q p root : Nat) (A : List Point) (L : Line) : Bool :=
  L.k%q != 0 && powerCheck q p root L &&
  [L.i,L.j,L.l,L.m].all (incidence q A L) &&
  (List.range 5).all (degreeFour q A L)

def linesOK (q p root : Nat) (A : List Point) (rows : List Row) : Bool :=
  root != 1 && root^p%q == 1 && rows.all (fun r => lineOK q p root A r.2)

def canonical (q p root : Nat) (A : List Point) (L M : Line) : Bool :=
  let w := A[L.i]?.getD markP
  let v := A[M.i]?.getD markP
  w.x==1 && w.y==1 && v.x==1 && v.y==1 && w != v &&
  lineOK q p root A L && lineOK q p root A M

def target (p s : Nat) (D : List Nat) (i : Nat) : Nat :=
  (p-1)*(6+s*D.count i)

def rational (q : Nat) : Nat :=
  (((List.range q).map (fun y =>
    ((List.range q).filter (fun z => form q 1 y z == 0)).length)).sum) +
  ((List.range q).filter (fun z => form q 0 1 z == 0)).length + 1

end BranchPrym
