import NineData

namespace NineTable

structure Vec4 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving DecidableEq, Repr

def leftMap (x : Vec4) : Vec4 :=
  ⟨(x.a-x.d)/2,(x.b+x.c)/2,(-x.b+x.c)/2,(x.a+x.d)/2⟩

def rightMap (x : Vec4) : Vec4 :=
  ⟨(x.a+x.c)/2,(x.b+x.d)/2,(-x.a+x.c)/2,(-x.b+x.d)/2⟩

def change (x : Vec4) : Vec4 :=
  ⟨x.a+x.b-x.c,x.a-x.b+x.d,-x.a-x.c+x.d,x.b+x.c+x.d⟩

def det (x y z t : Vec4) : ℤ :=
  (x.a*y.b-x.b*y.a)*(z.c*t.d-z.d*t.c) -
  (x.a*y.c-x.c*y.a)*(z.b*t.d-z.d*t.b) +
  (x.a*y.d-x.d*y.a)*(z.b*t.c-z.c*t.b) +
  (x.b*y.c-x.c*y.b)*(z.a*t.d-z.d*t.a) -
  (x.b*y.d-x.d*y.b)*(z.a*t.c-z.c*t.a) +
  (x.c*y.d-x.d*y.c)*(z.a*t.b-z.b*t.a)

def tangent : List Vec4 → List Vec4 → ℤ
  | [x,y,z,t],[] => det (change x) y z t +
        det x (change y) z t +
        det x y (change z) t +
        det x y z (change t)
  | [x,y,z],[t] => det (change x) y z t +
        det x (change y) z t +
        det x y (change z) t
  | [x,y],[z,t] => det (change x) y z t +
        det x (change y) z t
  | [x],[y,z,t] => det (change x) y z t
  | _,_ => 0

def minor : List Vec4 → ℤ
  | [x,y,z,t] => det x y z t
  | _ => 0

/-- Twice the row labels. -/
def x0 : Vec4 := ⟨2,0,0,0⟩
def x1 : Vec4 := ⟨0,2,0,0⟩
def x2 : Vec4 := ⟨0,0,2,0⟩
def x3 : Vec4 := ⟨0,0,0,2⟩
def k1 : Vec4 := ⟨1,-1,1,1⟩
def k2 : Vec4 := ⟨1,-1,-1,-1⟩
def k3 : Vec4 := ⟨1,1,-1,1⟩
def k4 : Vec4 := ⟨1,1,1,-1⟩

def rows : V → List Vec4 :=
  ![[x0,x3,⟨1,-1,-1,1⟩,⟨1,-1,1,-1⟩],[⟨1,1,1,1⟩,⟨1,1,-1,-1⟩,x1,x2],
    [x0,x2],[x0,x2],[x3,x1],[x3,x1],[],[]]

def normals : V → List Vec4 := ![[],[],[k1],[k2],[k3],[k4],[k1,k4],[k2,k3]]

structure Part where
  r : List Vec4
  power : ℕ
  flags : List ℕ

def choose (n : ℕ) (h : List Vec4) : List Vec4 → List Part
  | [] => [⟨h,0,[]⟩]
  | a::l =>
      let t := choose (n+1) h l
      t ++ t.map fun u => ⟨a::u.r,u.power+1,n::u.flags⟩

def sectionRows (u : Vec4 → Vec4) (i : V) :=
  choose 0 ((normals i).map u) ((rows i).map u)

structure Mono where
  l : Part
  r : Part
  value : ℤ

def terms (i j : V) : List Mono :=
  (sectionRows leftMap i).flatMap fun l =>
    (sectionRows rightMap j).filterMap fun r =>
      if l.r.length + r.r.length = 4 then
        let a := minor (l.r ++ r.r)
        if a = 0 then none else some ⟨l,r,a⟩
      else none

def coeff (i j : V) (m : Mono) : ℤ :=
  let power := (normals i).length + (normals j).length + m.l.power + m.r.power
  (-8)^power

def tangentSum (i j : V) : ℤ :=
  ((terms i j).map fun m =>
    coeff i j m * 4*m.value^3 * tangent m.l.r m.r.r).sum

def mass (i j : V) : ℤ :=
  ((terms i j).map fun m => coeff i j m * m.value^4).sum

def signAt (m : ℕ) (t : ℕ) : ℤ := if m.testBit t then -1 else 1

def partSign (s : ℕ) (p : Part) : ℤ := (p.flags.map (signAt s)).prod

def gauss (s t : ℕ) (m : Mono) : ℤ × ℤ :=
  let x := partSign s m.l * partSign t m.r * m.value^2
  match m.r.power with
  | 1 => (0,x)
  | 2 => (-x,0)
  | 3 => (0,-x)
  | _ => (x,0)

def normSq (i j : V) (s t : ℕ) : ℤ :=
  let z := ((terms i j).map (gauss s t)).sum
  z.1^2 + z.2^2

def numSigns (i : V) := 2^(rows i).length

def checkNorm (i j : V) : Bool :=
  (List.range (numSigns i)).all fun s =>
   (List.range (numSigns j)).all fun t => decide (16 ≤ normSq i j s t)

def certified (i j : V) : Bool :=
  decide (tangentSum i j = 262144 * charges i j ∧ 65536 ≤ mass i j) && checkNorm i j

end NineTable
