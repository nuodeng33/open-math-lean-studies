import NineMark

/-!
In the coordinates of (612.1), we keep all the signed, actually rotated
row lists from the two diagrams. Row selection in `NineTable.sectionRows`
includes the mandatory support normals. A term with r selected rows in
total has common coefficient (-8)^r before divisions by 2 on each side.
-/
namespace KSFull
open NineTable

abbrev R := Fin 4
abbrev I := R × R
abbrev Row := R → ℤ

def basis : R → Vec4 :=
  ![⟨1,0,0,0⟩, ⟨0,1,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,1⟩]

def entry (v : Vec4) : Row := ![v.a,v.b,v.c,v.d]

def replace (v : Vec4) (i : R) (x : ℤ) : Vec4 :=
  ![⟨x,v.b,v.c,v.d⟩, ⟨v.a,x,v.c,v.d⟩, ⟨v.a,v.b,x,v.d⟩, ⟨v.a,v.b,v.c,x⟩] i

def delta (i j : R) : ℤ := if i = j then 1 else 0

/-- The ordinary coefficient of t in each slot and the corresponding
coefficient of X. The first and fourth rows of X enter on the left. -/
structure Affine where
  t : Vec4
  x : Vec4

def make (left : Bool) (v : Vec4) : Affine :=
  ⟨v, if left then ⟨v.a,0,0,v.d⟩ else ⟨0,v.b,v.c,0⟩⟩

def rr (f : Vec4 → Vec4) : List (List Vec4) :=
  (List.finRange 8).flatMap fun i => (sectionRows f i).map Part.r

def all : List (List Affine) :=
  (rr leftMap).flatMap fun l =>
    (rr rightMap).map fun r => l.map (make true) ++ r.map (make false)

/-- In a slot with three selected terms, the remaining t letter
comes from the exponent. -/
def hy (a b c : Affine) (i : R) := det a.t b.t c.t (basis i)

/-- In a slot with five terms, exactly one X letter is retained. -/
def hx (a b c d e : Affine) (i : R) :=
  entry a.x i * det b.t c.t d.t e.t -
  entry b.x i * det a.t c.t d.t e.t +
  entry c.x i * det a.t b.t d.t e.t -
  entry d.x i * det a.t b.t c.t e.t +
  entry e.x i * det a.t b.t c.t d.t

/-- Cramer's numerator for the X,Y coefficient, including the common
twist. The common factor 2 outside the matrix is left out. -/
def mix (a b c d : Affine) (m : ℤ) (p : I) :=
  let put (v : Affine) := replace v.t p.2 (entry v.x p.1)
  delta p.1 p.2*m - 2*det (put a) (put b) (put c) (put d)

structure Mixed where
  m : ℤ
  q : I → ℤ

def read4 : List Affine → Option Mixed
  | [a,b,c,d] =>
    let m := det a.t b.t c.t d.t
    if m = 0 then none else some ⟨m, mix a b c d m⟩
  | _ => none

def read3 : List Affine → Option Row
  | [a,b,c] => some (hy a b c)
  | _ => none

def read5 : List Affine → Option Row
  | [a,b,c,d,e] => some (hx a b c d e)
  | _ => none

def YRows := all.filterMap read3
def XRows := all.filterMap read5
def XYRows := all.filterMap read4

def pureMoment (xs : List Row) (i j k l : R) : ℤ :=
  (xs.map fun v => v i * v j * v k * v l).sum

def mass4 := (XYRows.map fun w => w.m^4).sum

def linear (i : I) : ℤ := (XYRows.map fun w => w.m^3 * w.q i).sum

def quad (i j : I) : ℤ := (XYRows.map fun w => w.m^2 * w.q i * w.q j).sum

def W4 (i j k l : R) : ℤ :=
  delta i j * delta k l + delta i k * delta j l + delta i l * delta j k

set_option maxRecDepth 12000
set_option maxHeartbeats 14000000

theorem count : all.length = 2500 ∧ YRows.length = 576 ∧ XRows.length = 576 ∧
    XYRows.length = 374 := by decide +kernel

theorem massCheck : mass4 = 7424 := by decide +kernel

theorem originalMass : mass4 * 4096 = aggregate mass := by
  rw [massCheck,massTotal]
  norm_num

end KSFull
