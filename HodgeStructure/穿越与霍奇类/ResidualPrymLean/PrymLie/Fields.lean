/-! The two node data for the quartic, verified by finite computations. -/
namespace PrymLie
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def poly (p t : Nat) (f : List Nat) : Nat := f.foldr (fun a v => (a + t*v)%p) 0

def evalPair (p n a b : Nat) (f : List Nat) : Nat × Nat :=
  f.foldr (fun c v => ((c + a*v.1 + n*b*v.2)%p, (a*v.2 + b*v.1)%p)) (0,0)

def legPlus (p x : Nat) : Nat :=
    if x % p = 0 then 1 else if x^((p-1)/2) % p = 1 then 2 else 0

def summands (n : Nat) (u : Nat → Nat) : Nat :=
   ((List.range n).map u).sum

def D7 : List Nat := [3,2,0,6,1,0,1]
def D11 : List Nat := [9,0,8,0,1,9,5]

def firstCount (p : Nat) (f : List Nat) : Nat :=
  legPlus p (f.getLast?.getD 0) + summands p (fun a => legPlus p (poly p a f))

def secondCount (p n : Nat) (f : List Nat) : Nat :=
  2 + summands p (fun a => summands p (fun b =>
       let z := evalPair p n a b f
       legPlus p (z.1*z.1+(p-n)*z.2*z.2)))

theorem small_fields : legPlus 7 3 = 0 ∧ legPlus 11 2 = 0 ∧
    firstCount 7 D7 = 10 ∧ firstCount 11 D11 = 16 := by decide +kernel

theorem next_fields : secondCount 7 3 D7 = 62 ∧ secondCount 11 2 D11 = 126 := by
  decide +kernel

def jac (p n h : Nat) : Nat := (n*n+h)/2-p
def coeff (p q h : Nat) : Int :=
  let c := Int.ofNat (q+1)
  let s := c-Int.ofNat h
  (2*s^3*(s-2*c)) % (Int.ofNat p)

theorem field_cert :
    jac 7 (firstCount 7 D7) (secondCount 7 3 D7) = 2*37 ∧
    jac 11 (firstCount 11 D11) (secondCount 11 2 D11) = 4*9*5 ∧
    coeff 37 49 (secondCount 7 3 D7) = 15 ∧
    coeff 3 121 (secondCount 11 2 D11) = 1 ∧
    coeff 5 121 (secondCount 11 2 D11) = 4 := by
  rw [small_fields.2.2.1, small_fields.2.2.2, next_fields.1, next_fields.2]
  decide +kernel

end PrymLie
