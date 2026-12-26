import Mathlib.Data.Nat.Choose.Basic
namespace ChapterSixVolume
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
def U : Nat := 2^36
def A : Nat := 707107
def B : Nat := 24000000
def Cn : Nat := 1123
def Cd : Nat := 288000
def qd : Nat := 528
def slots : List Nat := [40,38,37,36,35,34,33,32,31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,3]
def D (j:Nat) := if j%2=0 then 20 else 18
def e (j:Nat) := D j+2-j/2
def ceilDiv (x y:Nat) := (x+y-1)/y
def rad (n k j:Nat) := U*(Cn*k)^e j*B^(e j-2*(j%2))/(Cd^e j*(A*n)^(e j-2*(j%2)))
def shift0 (n m j:Nat) :=
  let i:=j/2
  let z:=e j
  let start := ((List.range (D j+1)).filter (fun l=>i<l)).foldl
    (fun acc l=>acc+Nat.choose l i*m^(l-i)*qd^(z-(l-i))*B^2) 0
  let hd:=(z-1)*Nat.choose (D j+2) i*m^z*(if j%2=0 then B^2 else (A*n)^2)
  ceilDiv (U*(start+hd)) (qd^z*B^2)
def shift1 (n m j:Nat) :=
  if j%2=0 then 0 else ceilDiv (U*Nat.choose 19 (j/2)*m^(e j-1)*(A*n)) (qd^(e j-1)*B*2880)
def extra (n k:Nat) : Bool :=
  decide ((Cn*k)^3*B^7≥Cd^3*(A*n)^7 ∧ 22*(Cn*k)^4*B^8≥Cd^4*(A*n)^8)
def update (j r s : Nat) (pg : Nat × Nat) : Nat × Nat :=
  let (p,g):=pg
  let w:=44-j
  if r≥U+s then (p,g+w*p) else
  let v:=min r ((U+r-s)/2)
  if v=0 then (0,0) else
  let a:= if r≥U then U/2 else 0
  (p*v/U,(g*v+w*a*p)/U)
def rowData (n m j:Nat) : Nat×Nat×Nat := (j,shift0 n m j,shift1 n m j)
def stepRow (n k:Nat) (pg:Nat×Nat) (row:Nat×Nat×Nat) :=
  let (j,s,t):=row
  update j (rad n k j) (s+(k+1)*t) pg
def cellRaw (n m k:Nat) :=
  (slots.map (rowData n m)).foldl (stepRow n k) (U,0)
def cell (n m k:Nat) :=
  if extra n k then cellRaw n m k else (0,0)
def contribution (n m:Nat) : Nat :=
  let rows:=slots.map (rowData n m)
  (List.range 288).foldl (fun acc k=>
    if extra n k then
      let (p,g):=rows.foldl (stepRow n k) (U,0)
      acc+g+(if m=24 then 48*p else 0)
    else acc) 0
def losses n := 812*24*288*U - (List.range 24).foldl (fun a m=>a+contribution n (m+1)) 0
theorem test1 : cell 24 24 287=(68548946516,55285322220924) := by decide +kernel
theorem test2 : cell 1 1 287=(68719476736,55662776156160) := by decide +kernel
theorem test3 : cell 12 7 170=(23914308844,18987961222143) := by decide +kernel
theorem test4 : cell 24 24 150=(0,0) := by decide +kernel
theorem contribution_sample : contribution 24 24=2148868076454076 := by decide +kernel
#print axioms contribution_sample
end ChapterSixVolume
