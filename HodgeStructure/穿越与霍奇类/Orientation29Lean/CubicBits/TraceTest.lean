import CubicBits.Lanes

namespace CubicBits

def aux : Nat := 291103
def phase : Nat := 97447

def sampleA : List Nat := [3,1644,2465,2467,3288,4929]
def sampleB : List Nat := [3,1934,2900,2902,3868,5799]

def weighted (f : List Nat) (i : Nat) : Nat :=
  ((f.foldl (fun a t => ((a.1+i)%29,a.2+t*(phase^a.1%aux))) (0,0)).2)%aux

def euler (u : Nat) : Nat :=
  ((List.range 18).foldl (fun z i =>
    z*z%aux * (if (145551:Nat).testBit (17-i) then u else 1) %aux) 1)

def mark (p : Nat) (f : List Nat) (k : Nat) : Nat :=
  let i := 2^k%29
  let y := weighted f i * weighted f (29-i) % aux
  let a := euler (y*(y+aux-4*p)%aux)
  if a==1 then 0 else if a==aux-1 then 1 else 16384

def mask (p : Nat) (f : List Nat) : Nat :=
  (List.range 14).foldl (fun m i => m+2^i*mark p f i) 0

def cycle (m i : Nat) : Nat :=
  ((m <<< i) ||| (m >>> (14-i))) &&& 16383

def packet (p u t : Nat) (x : Row) : Nat :=
  let a := mask p (histogram p u t x)
  if 0<a && a<16384 then
    (List.range 14).foldl (fun m i => min m (cycle a i)) a
  else 0

def fruit (x : Row) : Bool :=
  let L := sampleA.map (fun t => packet 4931 A t x)
  let R := sampleB.map (fun t => packet 5801 B t x)
  !L.contains 0 && !R.contains 0 && L.all (fun z => !R.contains z)

def patch1 : List Row := [(1,1,1,26),(1,1,2,25),(1,1,3,24),(1,1,4,23),(1,1,5,22)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 9000000 in
theorem tested1 : patch1.all fruit = true := by decide +kernel

def patch2 : List Row := [(1,1,6,21),(1,1,7,20),(1,1,8,19),(1,1,9,18),(1,1,10,17)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 9000000 in
theorem tested2 : patch2.all fruit = true := by decide +kernel

def patch3 : List Row := [(1,1,11,16),(1,1,12,15),(1,1,13,14),(1,1,28,28),(1,2,3,23)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 9000000 in
theorem tested3 : patch3.all fruit = true := by decide +kernel

def patch4 : List Row := [(1,2,4,22),(1,2,5,21),(1,2,6,20),(1,2,7,19),(1,2,8,18)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 9000000 in
theorem tested4 : patch4.all fruit = true := by decide +kernel

def patch5 : List Row := [(1,2,9,17),(1,2,10,16),(1,2,12,14),(1,2,27,28),(1,3,4,21)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 9000000 in
theorem tested5 : patch5.all fruit = true := by decide +kernel

def patch6 : List Row := [(1,3,5,20),(1,3,8,17),(1,3,11,14),(1,3,12,13),(1,3,26,28)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 9000000 in
theorem tested6 : patch6.all fruit = true := by decide +kernel

def patch7 : List Row := [(1,4,5,19),(1,4,7,17),(1,4,25,28),(1,4,26,27),(1,5,7,16)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 9000000 in
theorem tested7 : patch7.all fruit = true := by decide +kernel

def patch8 : List Row := [(1,5,9,14),(1,5,11,12),(1,5,24,28),(1,7,24,26),(1,8,21,28)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 9000000 in
theorem tested8 : patch8.all fruit = true := by decide +kernel

def patch9 : List Row := [(1,9,20,28),(1,12,17,28),(1,12,18,27)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 9000000 in
theorem tested9 : patch9.all fruit = true := by decide +kernel

def normalForms : List Row :=
  patch1 ++ patch2 ++ patch3 ++ patch4 ++ patch5 ++ patch6 ++ patch7 ++ patch8 ++ patch9

theorem trace_checked : normalForms.all fruit = true := by
  simp only [normalForms, List.all_append, tested1,tested2,tested3,tested4,tested5,tested6,tested7,tested8,tested9, Bool.true_and]

end CubicBits
