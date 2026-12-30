import Init

namespace CubicBits

def labels : List Nat := [3,7,8,9,11,12,13]

def convolve (a : List Nat) (j : Nat) : List Nat :=
  (List.range 29).map (fun k =>
    ((List.range j).foldl (fun y t => y+a.getD ((k+29+j-1-(2*t))%29) 0) 0)%4)

def rootIdx : List Nat := [8,12,13,14,15,16,17,21]

def square : List Nat :=
  (List.range 29).map (fun k =>
    (rootIdx.filter (fun t => rootIdx.contains ((k+29-t)%29))).length%4)

set_option maxHeartbeats 2000000 in
theorem dyadic :
    labels.foldl convolve (1::List.replicate 28 0) = square := by
  decide +kernel

def signAt (j k : Nat) : Nat :=
  ((labels.filter (fun i => 14 < (j*2^k*i)%29)).length +
    if 14 < j*2^k%29 then labels.length else 0)%2

def signRow (j : Nat) : Nat := signAt j 0 + 2*signAt j 1 + 4*signAt j 2

theorem independent_signs :
    [1,2,3,6].map signRow = [2,5,1,4] := by decide +kernel

def productSign (m j : Nat) : Nat :=
  ((List.range 3).foldl (fun a i =>
    if m.testBit i then a+signAt j i else a) 0)%2

theorem every_product_mixed :
    (List.range' 1 7).all (fun m =>
      ([1,2,3,6].any (fun j => productSign m j==0)) &&
      ([1,2,3,6].any (fun j => productSign m j==1))) = true := by decide +kernel

def labelExp (j i : Nat) : Int :=
  let a := j%29
  if i==0 then (if a>14 then 1 else 0)
  else if i==1 then 0 else if min a (29-a)==i then 1 else 0

def expAt (k i : Nat) : Int :=
  (labels.foldl (fun x j => x+labelExp (2^k*j) i) 0)-7*labelExp (2^k) i

theorem recurrence :
    (List.range 15).map (fun i => expAt 3 i - expAt 0 i - expAt 1 i) =
      [-2,0,8,-2,0,0,0,-2,-8,0,0,-2,0,-2,0] := by decide +kernel

def sineRatio (i z : Nat) : Nat :=
  (List.range i).foldl (fun x j => (x+z^((30+2*j-i)%29))%59) 0

def radicand (z : Nat) : Nat := labels.foldl (fun x i => (x*sineRatio i z)%59) 1

theorem split_29 :
    labels.foldl (· * ·) 1 % 29 = 20 ∧ 7^2%29=20 := by decide +kernel

theorem detects_59 :
    3^29%59=1 ∧ ([3,9,22].map radicand = [20,52,8]) ∧
    ([20,52,8].map (fun x : Nat => x^29%59) = [1,58,58]) := by decide +kernel

end CubicBits
