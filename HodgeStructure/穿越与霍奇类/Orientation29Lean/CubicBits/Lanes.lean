import CubicBits.Readings

namespace CubicBits

def allSlots (p : Nat) := (1 <<< (16*p))-1

def ones (p : Nat) : Nat := allSlots p/65535

def rotate (p t m : Nat) : Nat := (m <<< (16*t)) % allSlots p

def logs (p g : Nat) : Nat :=
  ((List.range (p-1)).foldl (fun a i =>
    (a.1*g%p, a.2 ||| ((i%29) <<< (16*a.1)))) (1,0)).2

def foldDigit (s v : Nat) : Nat :=
  (v &&& (31*s)) + 3*((v &&& (65504*s)) >>> 5)

def reduceDigits (s v : Nat) : Nat :=
  let m := foldDigit s (foldDigit s (foldDigit s v))
  m - 29*(((m + 32739*s) &&& (32768*s)) >>> 15)

def mixed (p m t : Nat) (x : Row) : Nat :=
  let (a,b,c,_) := x
  let s := ones p
  reduceDigits s (a*m+b*rotate p 1 m + c*rotate p t m)
    + 64*(1+(1 <<< 16)+(1 <<< (16*t)))

def frequency (p m i : Nat) : Nat :=
  let s := ones p
  let nz := (((m ^^^ (i*s))+32767*s) &&& (32768*s)) >>> 15
  p-(nz%65535)

def histogram (p m t : Nat) (x : Row) : List Nat :=
  let r := mixed p m t x
  (List.range 29).map (frequency p r)

def A : Nat := logs 4931 6
def B : Nat := logs 5801 3

def oneSlot (x : Nat) : Nat := reduceDigits 1 x

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem slotReduction : (List.range 2353).all (fun x => oneSlot x == x%29) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem benchmark : (histogram 4931 A 3 (1,1,1,26)).sum = 4928 := by
  decide +kernel

end CubicBits
