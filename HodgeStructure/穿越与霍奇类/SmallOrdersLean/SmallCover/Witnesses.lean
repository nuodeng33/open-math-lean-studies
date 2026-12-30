import SmallCover.Rules

namespace SmallCover

def target (L k : Nat) : List Nat :=
  if L == 24 then
    if k == 6 then [2,1,3,2] else
    if k == 9 then [1,2,2,3] else
    []
  else
  if L == 28 then
    if k == 12 then [2,2,1,3,2,2] else
    if k == 18 then [2,1,2,2,3,2] else
    if k == 30 then [2,1,3,1,3,2] else
    if k == 33 then [1,2,2,2,2,3] else
    if k == 45 then [1,2,1,3,2,3] else
    if k == 51 then [1,1,2,2,3,3] else
    []
  else
  if L == 32 then
    if k == 24 then [2,2,2,1,3,2,2,2] else
    if k == 36 then [2,2,1,2,2,3,2,2] else
    if k == 60 then [2,2,1,1,3,3,2,2] else
    if k == 66 then [2,1,2,2,2,2,3,2] else
    if k == 90 then [2,1,2,3,1,2,3,2] else
    if k == 102 then [2,1,3,2,2,1,3,2] else
    if k == 126 then [2,1,1,1,3,3,3,2] else
    if k == 129 then [1,2,2,2,2,2,2,3] else
    if k == 153 then [1,2,2,3,1,2,2,3] else
    if k == 165 then [1,2,3,2,2,1,2,3] else
    if k == 189 then [1,2,3,1,3,1,2,3] else
    if k == 195 then [1,1,2,2,2,2,3,3] else
    if k == 219 then [1,1,2,3,1,2,3,3] else
    if k == 231 then [1,1,1,2,2,3,3,3] else
    []
  else
  if L == 36 then
    if k == 12 then [2,2,1,3,2,2] else
    if k == 18 then [2,1,2,2,3,2] else
    if k == 30 then [2,1,1,3,3,2] else
    if k == 33 then [1,2,2,2,2,3] else
    if k == 45 then [1,2,3,1,2,3] else
    if k == 51 then [1,1,2,2,3,3] else
    []
  else
  if L == 120 then
    if k == 2640 then [2,2,2,2,1,2,3,2,2,1,2,3,2,2,2,2] else
    if k == 6168 then [2,2,2,1,3,2,2,2,2,2,2,1,3,2,2,2] else
    if k == 8580 then [2,2,1,2,2,2,2,3,1,2,2,2,2,3,2,2] else
    if k == 9252 then [2,2,1,2,2,3,2,2,2,2,1,2,2,3,2,2] else
    if k == 11220 then [2,2,1,2,1,2,3,3,1,1,2,3,2,3,2,2] else
    if k == 15420 then [2,2,1,1,3,3,2,2,2,2,1,1,3,3,2,2] else
    if k == 16962 then [2,1,2,2,2,2,3,2,2,1,2,2,2,2,3,2] else
    if k == 20490 then [2,1,2,3,2,2,2,2,2,2,2,2,1,2,3,2] else
    if k == 23130 then [2,1,2,3,1,2,3,2,2,1,2,3,1,2,3,2] else
    if k == 26214 then [2,1,1,2,2,3,3,2,2,1,1,2,2,3,3,2] else
    if k == 29070 then [2,1,3,3,2,2,2,1,3,2,2,2,1,1,3,2] else
    if k == 31710 then [2,1,1,3,1,2,3,3,1,1,2,3,1,3,3,2] else
    if k == 32382 then [2,1,1,1,3,3,3,2,2,1,1,1,3,3,3,2] else
    if k == 33153 then [1,2,2,2,2,2,2,3,1,2,2,2,2,2,2,3] else
    if k == 33825 then [1,2,2,2,2,3,2,2,2,2,1,2,2,2,2,3] else
    if k == 36465 then [1,2,2,2,3,3,1,2,2,3,1,1,2,2,2,3] else
    if k == 39321 then [1,2,2,3,1,2,2,3,1,2,2,3,1,2,2,3] else
    if k == 42405 then [1,2,1,2,2,3,2,3,1,2,1,2,2,3,2,3] else
    if k == 45045 then [1,2,1,2,3,3,1,3,1,3,1,1,2,3,2,3] else
    if k == 48573 then [1,2,3,3,1,1,2,3,1,2,3,3,1,1,2,3] else
    if k == 50115 then [1,3,2,2,2,2,1,3,1,3,2,2,2,2,1,3] else
    if k == 54315 then [1,1,2,3,2,3,2,2,2,2,1,2,1,2,3,3] else
    if k == 56283 then [1,3,2,3,1,2,1,3,1,3,2,3,1,2,1,3] else
    if k == 56955 then [1,1,2,3,1,3,3,2,2,1,1,3,1,2,3,3] else
    if k == 59367 then [1,3,3,2,2,1,1,3,1,3,3,2,2,1,1,3] else
    if k == 62895 then [1,1,3,3,2,3,2,1,3,2,1,2,1,1,3,3] else
    []
  else
  []

def strategy (r : Row) : Step :=
  let (n,a,b,c,_) := r
  if n == 7 then
    if a == 2 && b == 4 && c == 4 then (1,14,5,3) else
    if a == 3 && b == 3 && c == 3 then (1,14,11,9) else
    if a == 1 && b == 1 && c == 1 then (1,14,13,3) else
    if a == 3 && b == 6 && c == 6 then (1,14,11,1) else
    if a == 1 && b == 2 && c == 2 then (1,14,13,5) else
    if a == 5 && b == 5 && c == 5 then (1,14,9,1) else
    (0,0,0,0)
  else
  if n == 15 then
    if a == 2 && b == 8 && c == 10 then (1,30,13,7) else
    if a == 5 && b == 5 && c == 7 then (1,30,23,17) else
    if a == 1 && b == 4 && c == 5 then (1,30,29,11) else
    if a == 10 && b == 10 && c == 11 then (1,30,19,1) else
    (0,0,0,0)
  else
  if n == 16 then
    if a == 2 && b == 4 && c == 13 then (1,16,15,14) else
    if a == 3 && b == 3 && c == 12 then (1,16,9,10) else
    if a == 3 && b == 5 && c == 12 then (3,32,29,27) else
    if a == 4 && b == 4 && c == 11 then (3,32,21,19) else
    if a == 1 && b == 7 && c == 12 then (3,32,31,25) else
    if a == 4 && b == 4 && c == 9 then (3,32,23,17) else
    if a == 4 && b == 9 && c == 9 then (1,16,11,14) else
    if a == 6 && b == 7 && c == 7 then (1,16,13,10) else
    if a == 1 && b == 7 && c == 11 then (2,16,15,11) else
    if a == 3 && b == 5 && c == 9 then (2,16,13,9) else
    if a == 5 && b == 7 && c == 10 then (3,32,27,25) else
    if a == 6 && b == 6 && c == 9 then (3,32,23,21) else
    if a == 1 && b == 3 && c == 5 then (2,16,15,3) else
    if a == 9 && b == 11 && c == 13 then (2,16,7,11) else
    if a == 1 && b == 1 && c == 4 then (1,16,11,6) else
    if a == 1 && b == 4 && c == 4 then (3,32,31,9) else
    if a == 6 && b == 12 && c == 15 then (1,16,13,2) else
    if a == 9 && b == 12 && c == 12 then (3,32,23,1) else
    if a == 2 && b == 2 && c == 3 then (3,32,29,7) else
    if a == 7 && b == 13 && c == 14 then (3,32,25,3) else
    if a == 2 && b == 4 && c == 5 then (1,16,15,6) else
    if a == 3 && b == 4 && c == 4 then (3,32,29,11) else
    if a == 11 && b == 11 && c == 12 then (1,16,9,2) else
    if a == 11 && b == 12 && c == 12 then (3,32,21,3) else
    if a == 1 && b == 5 && c == 5 then (3,32,31,11) else
    if a == 11 && b == 11 && c == 11 then (3,32,21,1) else
    if a == 1 && b == 3 && c == 6 then (3,32,31,13) else
    if a == 10 && b == 10 && c == 13 then (3,32,19,1) else
    (0,0,0,0)
  else
  if n == 18 then
    if a == 1 && b == 5 && c == 15 then (3,36,35,31) else
    if a == 2 && b == 4 && c == 15 then (1,18,17,16) else
    if a == 3 && b == 3 && c == 13 then (3,36,23,19) else
    if a == 3 && b == 3 && c == 14 then (1,18,11,10) else
    if a == 3 && b == 6 && c == 13 then (2,18,5,3) else
    if a == 3 && b == 7 && c == 13 then (3,36,29,33) else
    if a == 4 && b == 5 && c == 12 then (2,18,13,12) else
    if a == 5 && b == 5 && c == 11 then (3,36,25,21) else
    if a == 1 && b == 1 && c == 3 then (3,36,23,15) else
    if a == 1 && b == 3 && c == 3 then (3,36,35,7) else
    if a == 1 && b == 3 && c == 6 then (2,18,17,3) else
    if a == 3 && b == 3 && c == 4 then (1,18,7,14) else
    if a == 5 && b == 15 && c == 17 then (3,36,31,3) else
    if a == 7 && b == 15 && c == 15 then (3,36,29,1) else
    if a == 10 && b == 12 && c == 15 then (2,18,1,12) else
    if a == 10 && b == 14 && c == 15 then (1,18,13,2) else
    if a == 1 && b == 3 && c == 7 then (3,36,35,15) else
    if a == 2 && b == 3 && c == 3 then (1,18,17,4) else
    if a == 2 && b == 3 && c == 6 then (2,18,11,3) else
    if a == 3 && b == 3 && c == 5 then (3,36,31,11) else
    if a == 8 && b == 15 && c == 15 then (1,18,5,10) else
    if a == 11 && b == 11 && c == 15 then (3,36,19,3) else
    if a == 11 && b == 12 && c == 15 then (2,18,7,12) else
    if a == 11 && b == 13 && c == 15 then (3,36,25,5) else
    (0,0,0,0)
  else
  if n == 20 then
    if a == 2 && b == 8 && c == 15 then (1,20,19,16) else
    if a == 5 && b == 5 && c == 12 then (1,20,11,14) else
    if a == 1 && b == 9 && c == 15 then (3,40,39,31) else
    if a == 3 && b == 7 && c == 15 then (3,40,37,33) else
    if a == 5 && b == 5 && c == 11 then (3,40,29,21) else
    if a == 5 && b == 5 && c == 13 then (3,40,27,23) else
    if a == 4 && b == 6 && c == 15 then (1,20,17,18) else
    if a == 5 && b == 5 && c == 14 then (1,20,13,12) else
    if a == 5 && b == 11 && c == 11 then (3,40,27,35) else
    if a == 7 && b == 9 && c == 9 then (3,40,33,25) else
    if a == 4 && b == 5 && c == 5 then (1,20,17,8) else
    if a == 14 && b == 15 && c == 15 then (1,20,13,2) else
    if a == 1 && b == 5 && c == 5 then (3,40,39,11) else
    if a == 3 && b == 5 && c == 5 then (3,40,37,13) else
    if a == 11 && b == 15 && c == 15 then (3,40,29,1) else
    if a == 13 && b == 15 && c == 15 then (3,40,27,3) else
    if a == 1 && b == 5 && c == 7 then (3,40,39,15) else
    if a == 13 && b == 13 && c == 15 then (3,40,21,5) else
    if a == 2 && b == 5 && c == 5 then (1,20,19,6) else
    if a == 12 && b == 15 && c == 15 then (1,20,11,4) else
    if a == 1 && b == 1 && c == 3 then (3,40,37,5) else
    if a == 5 && b == 17 && c == 19 then (3,40,23,15) else
    if a == 2 && b == 2 && c == 5 then (3,40,29,15) else
    if a == 9 && b == 15 && c == 18 then (3,40,31,5) else
    (0,0,0,0)
  else
  (0,0,0,0)

def certified (r : Row) : Bool :=
  let L := axis r.1
  let p := strategy r
  let s := moved r p
  let k := key (profile L r)
  permitted r p && 1 < s.1 && L%s.1 == 0 && matchTarget (profile L s) (target L k)

def accept (r : Row) : Bool :=
  !(valid r && active (profile (axis r.1) r)) || certified r

def search (n : Nat) : Bool :=
  (List.range n).all fun a =>
    (List.range n).all fun b =>
      (List.range n).all fun c => accept (table n a b c)

theorem accept_of_search {n a b c : Nat} (hs : search n = true)
    (ha : a < n) (hb : b < n) (hc : c < n) :
    accept (table n a b c) = true := by
  unfold search at hs
  simp only [List.all_eq_true, List.mem_range] at hs
  exact hs a ha b hb c hc

theorem certified_of_accept {r : Row} (ok : accept r = true)
    (hv : valid r = true) (hn : active (profile (axis r.1) r) = true) :
    certified r = true := by
  simpa [accept, hv, hn] using ok

end SmallCover
