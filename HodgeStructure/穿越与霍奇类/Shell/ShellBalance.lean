import ShellProject

namespace RootShell

def adj : Slot → List Slot :=
  ![[3,5,7,10,11,12,1,2,4,6,8,9],
    [0,14,16,18,17,20],
    [0,13,15,21,17,19],
    [0,22,31,15,16,23],
    [0,16,24,27,19,32],
    [0,25,33,15,18,28],
    [0,18,29,30,19,34],
    [0,25,26,23,27,29],
    [0,13,23,30,20,32],
    [0,21,27,28,20,34],
    [0,25,31,13,14,24],
    [0,22,33,14,21,29],
    [0,22,26,24,28,30],
    [2,8,10,45,37,40],
    [1,10,11,38,43,37],
    [2,3,5,39,45,42],
    [1,4,3,38,42,46],
    [1,2,37,42],
    [1,6,5,43,41,42],
    [2,4,6,40,42,44],
    [1,8,9,37,41,46],
    [2,9,11,39,37,44],
    [3,11,12,35,38,39],
    [8,3,7,35,45,46],
    [4,10,12,36,38,40],
    [5,7,10,36,43,45],
    [7,12,35,36],
    [4,9,7,36,44,46],
    [9,5,12,36,39,41],
    [6,7,11,35,43,44],
    [6,8,12,35,40,41],
    [3,10,38,45],
    [4,8,40,46],
    [5,11,39,43],
    [6,9,41,44],
    [23,29,30,22,26,47],
    [24,27,28,25,26,47],
    [17,20,13,14,21,47],
    [14,16,24,22,31,47],
    [15,21,28,22,33,47],
    [19,32,13,24,30,47],
    [20,34,18,28,30,47],
    [17,19,15,16,18,47],
    [14,18,29,25,33,47],
    [19,34,21,27,29,47],
    [13,15,23,25,31,47],
    [20,32,16,23,27,47],
    [37,40,41,42,44,46,35,36,38,39,43,45]]

/-- 24 times the directed coefficient in each of the three equations.
The arguments are ordered by subspace inclusion. -/
def flow24 (i j : Slot) (a : Axis) : ℤ :=
  if i = 0 then 8*read3 j a else
  if j = 47 then -8*read3 i a else
  if i.val < 13 then
    if w8 j = 16 then 16*read3 i a else 9*read3 j a - 12*read3 i a
  else
    if w8 i = 16 then -16*read3 j a else 12*read3 j a - 9*read3 i a

def amount (i j : Slot) : ℤ := flow24 i j 0 + flow24 i j 1 + flow24 i j 2
def positiveWay (i j : Slot) : Prop :=
  (i.val < j.val ∧ 0 < amount i j) ∨ (j.val < i.val ∧ amount j i < 0)

def sandwich (P : Block) (a : Axis) : Block :=
  mul P (fun u v => sig a u * P (pos a u) v)

def signed (i j : Slot) (a : Axis) (u v : Coord) :=
   flow24 i j a * (projector j u v - projector i u v)

def matchAt (i : Slot) (a : Axis) (u v : Coord) : Prop :=
    4 * ((adj i).map fun j => if j.val < i.val then signed j i a u v else 0).sum =
      w8 i * sandwich (projector i) a u v ∧
    4 * ((adj i).map fun j => if i.val < j.val then signed i j a u v else 0).sum =
      w8 i * sandwich (comp (projector i)) a u v

set_option maxRecDepth 6000
set_option maxHeartbeats 14000000

def good (e : Slot × Slot) : Bool :=
  if e.1.val < e.2.val then decide (0 < amount e.1 e.2) else decide (amount e.2 e.1 < 0)

theorem flowSuccess : typeEdges.all good = true := by decide +kernel

theorem flowOrientation {i j : Slot} (h : (i,j) ∈ typeEdges) :
    if i.val < j.val then 0 < amount i j else amount j i < 0 := by
  have t := List.all_eq_true.mp flowSuccess (i,j) h
  by_cases c : i.val < j.val <;> simpa [good,c] using t

end RootShell
