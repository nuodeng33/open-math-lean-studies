import Saturated

namespace SixRows

inductive Seed
  | ten | twelveA | twelveB | fifteen | sixteen | twenty

structure Four where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

structure Three where
  a : ℕ
  b : ℕ
  c : ℕ

structure Weights where
  n : ℕ
  e : ℕ
  q : ℕ
  r : ℕ
  x : Four
  y : Four
  u : Three
  v : Three
  z : Three

def table : Seed → Weights
  | .ten => ⟨10,1,7,7,⟨1,4,3,2⟩,⟨3,2,1,4⟩,⟨1,4,5⟩,⟨3,2,5⟩,⟨1,4,5⟩⟩
  | .twelveA => ⟨12,1,5,5,⟨1,3,1,7⟩,⟨1,3,7,1⟩,⟨1,5,6⟩,⟨3,7,2⟩,⟨1,5,6⟩⟩
  | .twelveB => ⟨12,1,5,5,⟨1,1,2,8⟩,⟨1,1,2,8⟩,⟨1,5,6⟩,⟨2,8,2⟩,⟨1,5,6⟩⟩
  | .fifteen => ⟨15,4,13,2,⟨1,4,5,5⟩,⟨1,4,5,5⟩,⟨5,5,5⟩,⟨1,4,10⟩,⟨1,2,12⟩⟩
  | .sixteen => ⟨16,7,3,13,⟨1,7,3,5⟩,⟨3,5,1,7⟩,⟨3,5,8⟩,⟨1,7,8⟩,⟨1,7,8⟩⟩
  | .twenty => ⟨20,9,3,3,⟨1,9,5,5⟩,⟨3,7,5,5⟩,⟨1,9,10⟩,⟨5,5,10⟩,⟨1,9,10⟩⟩

namespace Weights

def rest (s : Weights) : Four :=
  ⟨s.x.a,s.x.b,s.y.a*s.r%s.n,s.y.b*s.r%s.n⟩

def val4 (s : Weights) (x : Four) (k : ℕ) : ℕ :=
  x.a*k%s.n+x.b*k%s.n+x.c*k%s.n+x.d*k%s.n

def val3 (s : Weights) (x : Three) (k : ℕ) : ℕ :=
  x.a*k%s.n+x.b*k%s.n+x.c*k%s.n

def h (s : Weights) (x : Four) (k : ℕ) : ℕ := 3 - val4 s x k / s.n
def l (s : Weights) (x : Three) (k : ℕ) : ℕ := 2 - val3 s x k / s.n

def front (s : Weights) (x : Four) : Three :=
  ⟨x.a,x.b,(2*s.n - (x.a+x.b))%s.n⟩

def back (s : Weights) (x : Four) : Three :=
  ⟨x.c,x.d,(2*s.n - (x.c+x.d))%s.n⟩

abbrev liftable (s : Weights) (x : Four) : Prop :=
  (s.e=1 ∨ (x.a*s.e%s.n=x.b ∧ x.c*s.e%s.n=x.d)) ∧
  (x.a+x.b+x.c+x.d)%s.n=0 ∧
  0 < x.a ∧ x.a < s.n ∧ 0 < x.b ∧ x.b < s.n ∧
  0 < x.c ∧ x.c < s.n ∧ 0 < x.d ∧ x.d < s.n ∧
  0 < (front s x).c ∧ 0 < (back s x).c ∧
  Nat.gcd s.n (Nat.gcd x.a x.b) = 1

abbrev fits (s : Weights) : Prop :=
  2 ≤ s.n ∧ s.e*s.e%s.n=1 ∧ Nat.gcd s.n s.r = 1 ∧ Nat.gcd s.n s.q = 1 ∧
  (s.r=s.q ∨ s.r+s.q=s.n) ∧
  s.x.c + s.y.c*s.r%s.n=s.n ∧ s.x.d + s.y.d*s.r%s.n=s.n ∧
  s.liftable s.x ∧ s.liftable s.y

abbrev crosses (s : Weights) (k : ℕ) : Prop :=
  (s.val4 s.rest k = s.n ∧ s.val3 s.z k = s.n ∧
      s.val4 s.x k + s.val4 s.y (s.r*k) = 3*s.n) ∨
  (s.val4 s.rest k = 3*s.n ∧ s.val3 s.z k = 2*s.n ∧
      s.val4 s.x k + s.val4 s.y (s.r*k) = 5*s.n)

abbrev corners (s : Weights) (x : Four) (k : ℕ) : Prop :=
  s.val4 x k = s.n*(3 - (s.l s.u k + s.l s.v k)) ∧
  s.val4 x (s.q*k) = s.n*(2 + s.l s.v k - s.l s.u k) ∧
  s.h x k = s.h x (s.e*k) ∧ s.h x k = s.l s.u k + s.l s.v k ∧
  s.h x (s.q*k) + s.l s.v k = s.l s.u k + 1

abbrev readBack (s : Weights) (k : ℕ) : Prop :=
  s.l s.u k ≤ 1 ∧ s.l s.v k ≤ 1 ∧
  s.corners s.x k ∧ s.corners s.y k ∧
  (s.h s.x k = 1 ↔ s.h s.y (s.q*k) ≠ 1) ∧
  (s.r=s.q → s.l s.z k=s.l s.u k) ∧
  (s.r+s.q=s.n → s.l s.z k=s.l s.v k)

abbrev matchLines (s : Weights) (x : Four) : Prop :=
  ((∀ k : Fin s.n, Nat.gcd s.n k.val = 1 →
    s.l (s.front x) k.val = s.l s.u k.val ∧ s.l (s.back x) k.val = s.l s.v k.val) ∨
   (∀ k : Fin s.n, Nat.gcd s.n k.val = 1 →
    s.l (s.front x) k.val = s.l s.v k.val ∧ s.l (s.back x) k.val = s.l s.u k.val))

end Weights

theorem parameters (r : Seed) : (table r).fits := by
  cases r <;> decide +kernel

theorem crossing (r : Seed) : ∀ k : Fin (table r).n, Nat.gcd (table r).n k.val = 1 →
    (table r).crosses k.val := by
  cases r <;> decide +kernel

theorem signatures (r : Seed) : ∀ k : Fin (table r).n, Nat.gcd (table r).n k.val = 1 →
    (table r).readBack k.val := by
  cases r <;> decide +kernel

theorem fermat (r : Seed) :
    (table r).matchLines (table r).x ∧ (table r).matchLines (table r).y := by
  cases r <;> decide +kernel

end SixRows
