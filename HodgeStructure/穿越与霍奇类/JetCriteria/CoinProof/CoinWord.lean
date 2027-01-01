import Init
namespace CoinWord

def small (m : Nat) (x : Nat) : Nat := min (x%m) (m-(x%m))

def value (m : Nat) (p : List Nat) (x : Nat) : Nat :=
  if p.contains (small m x) then 1 else 0

def residue (m : Nat) (p w : List Nat) : Nat := (w.map (value m p)).sum % 2

def balanced (m : Nat) (w : List Nat) : Bool :=
  w.all (fun x => 0<x && x<m) && w.length%2==0 &&
    (List.range m).all (fun u => Nat.gcd m u != 1 ||
      2 * (w.map (fun x => (u*x)%m)).sum == m*w.length)

def zeroRelations (m : Nat) (p : List Nat) : Bool :=
  p.all (fun x => 0<x && 2*x<m) &&
  (List.range m).all fun i =>
    let r := i+1
    m%r != 0 || (List.range (m/r)).all fun a =>
        residue m p ((List.range r).map (fun j => a+j*(m/r))) == value m p (r*a)

def test (m : Nat) (p w : List Nat) : Bool :=
  balanced m w && zeroRelations m p && residue m p w == 1

theorem concat (m : Nat) (p w v : List Nat) :
    residue m p (w++v) = (residue m p w + residue m p v)%2 := by
  simp only [residue, List.map_append, List.sum_append]
  omega

theorem separate (m : Nat) (p w : List Nat) (h : test m p w = true)
    {v : List Nat} (hv : residue m p v = 0) : residue m p (v++w)=1 := by
  simp only [test, Bool.and_eq_true, beq_iff_eq] at h
  rw [concat, hv, h.2]

end CoinWord
