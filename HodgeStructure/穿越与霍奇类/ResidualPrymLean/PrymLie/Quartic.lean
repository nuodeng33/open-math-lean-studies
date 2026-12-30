import PrymLie.Add

/-! Values certifying the two degree-four substitutions and discriminants. -/
namespace PrymLie
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def quartic (p x y z : Nat) : Nat :=
  (x^3*y+x^2*z^2+x*y^3+y^3*z+
    (p-1)*(x^2*y^2+x*y*z^2+x*z^3+y^4+y^2*z^2+y*z^3)) % p

def substitute (p y z : Nat) (A B C : List Nat) : Bool :=
  (List.range 5).all (fun t => (List.range 5).all (fun r =>
      quartic p r (y*r+1) (z*r+t) ==
        (poly p t A*r^2 + poly p t B*r + poly p t C)%p))

def discriminant (p : Nat) (A B C D : List Nat) : Bool :=
  (List.range 7).all (fun i => (poly p i B ^ 2) % p ==
        (poly p i D + 4*poly p i A*poly p i C)%p)

def A7 : List Nat := [2,5,5]
def B7 : List Nat := [4,4,4,1]
def C7 : List Nat := [6,1,6,6]
def A11 : List Nat := [1,2,4]
def B11 : List Nat := [7,6,5,7]
def C11 : List Nat := [10,1,10,10]

def node (p a : Nat) (d : UV) (A : List Nat) (B : Cubic) : Bool :=
    A == [(a*d.a)%p,(a*d.b)%p,a] &&
    congruent p (p-1) d B &&
    d.d % p != 0 &&
    (List.range p).all (fun t => poly p t A != 0)

theorem quartic_seven :
    substitute 7 5 2 A7 B7 C7 = true ∧
    discriminant 7 A7 B7 C7 D7 = true ∧
    node 7 5 ⟨6,1,0,5⟩ A7 ⟨4,4,4,1⟩ = true := by decide +kernel

theorem quartic_eleven :
    substitute 11 3 7 A11 B11 C11 = true ∧
    discriminant 11 A11 B11 C11 D11 = true ∧
    node 11 4 U1 A11 ⟨7,6,5,7⟩ = true := by decide +kernel

theorem base_fields :
    substitute 7 5 2 A7 B7 C7 = true ∧
    substitute 11 3 7 A11 B11 C11 = true ∧
    jac 7 (firstCount 7 D7) (secondCount 7 3 D7) = 2*37 ∧
    jac 11 (firstCount 11 D11) (secondCount 11 2 D11) = 4*9*5 ∧
    coeff 37 49 (secondCount 7 3 D7) = 15 ∧
    coeff 3 121 (secondCount 11 2 D11) = 1 ∧
    coeff 5 121 (secondCount 11 2 D11) = 4 :=
  ⟨quartic_seven.1, quartic_eleven.1, field_cert⟩

theorem sylow (order : Nat)
    (h : jac 11 (firstCount 11 D11) (secondCount 11 2 D11) % order = 0)
    (k : 60 % order ≠ 0) (l : 36 % order ≠ 0) : order % 45 = 0 := by
  rw [base_fields.2.2.2.1] at h
  exact table_suffices order h k l

end PrymLie
