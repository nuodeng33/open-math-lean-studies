import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Basic

namespace Hinge

structure Source where
  deg : ℕ
  a : ℕ
  b : ℕ

def prime (p : ℕ) := p=3 ∨ p=5 ∨ p=7 ∨ p=11
def d (p : ℕ) := (p-1)/2

def base (p : ℕ) : List Source :=
  (List.range p).flatMap fun a => (List.range p).map fun b => ⟨p,a,b⟩

def extra : List Source := [⟨22,1,2⟩,⟨22,3,6⟩]

def good (p : ℕ) (s : Source) : Bool :=
  (s.deg == p && 0<s.a && 0<s.b && s.a+s.b<p) ||
  (p == 11 && s.deg == 22 && (s.a == 1 || s.a == 3) && s.b == 2*s.a)

def lift (s : Source) (k : ℕ) := if s.deg == 22 && k%2 == 0 then k+11 else k

def north (s : Source) (k : ℕ) : Bool :=
  (s.a * lift s k)%s.deg + (s.b * lift s k)%s.deg < s.deg

def fits (p : ℕ) (s : Source) (t : ℕ) (rev : Bool) : Bool :=
  good p s && north s 1 && (List.range (d p-1)).all fun i =>
    (if rev then north s (i+2) else !(north s (i+2))) == t.testBit i

def has (p t : ℕ) (xs : List Source) (rev : Bool) :=
  xs.any fun s => fits p s t rev

def both (p t : ℕ) := has p t (base p) false && has p t (base p) true

def partialOK (p t : ℕ) := has p t (base p) false || has p t (base p) true

def complete (p t : ℕ) :=
  partialOK p t || (has p t extra false && has p t extra true)

def options (p : ℕ) := List.range (2 ^ (d p-1))

set_option maxHeartbeats 2400000 in
theorem checks (p : ℕ) (hp : prime p) :
    (options p).any (both p) = true ∧ (options p).all (complete p) = true := by
  rcases hp with rfl|rfl|rfl|rfl <;> decide

set_option maxHeartbeats 2400000 in
theorem gap : (options 11).filter (fun t => !(partialOK 11 t)) = [4,11] := by decide

theorem counts (a : ℕ) (ha : a=1 ∨ a=3) :
    let b := 2*a
    let c := 22-a-b
    0 < c ∧ c%2=1 ∧ a%2=1 ∧ 0 < c%11 ∧
    a + 2*(b/2) + c%11 = 11 ∧
    (10-a) + 2*(10-b/2) + (10-c%11) = 29 := by
  rcases ha with rfl|rfl <;> decide

end Hinge
