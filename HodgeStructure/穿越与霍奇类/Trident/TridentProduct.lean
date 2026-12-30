import TridentCut
import Mathlib.Algebra.Ring.Defs

namespace Cross

structure Jet (B : Type*) where
  x : B
  y : B
  z : B

variable {B : Type*} [CommRing B]

def mult (a b : Jet B) : Jet B :=
  ⟨a.x*b.x, a.x*b.y+a.y*b.x, a.x*b.z+a.y*b.y+a.z*b.x⟩

def part (f : ℕ → B) : Jet B := ⟨f 0, f 1, f 2⟩

-- The first two inputs are the anchored ordinary factors, the third
-- represents the reciprocal Chern character of the auxiliary endomorphisms.
structure ProductData (r : B →+ B) (f : ℕ → B) where
  P : Jet B
  Q : Jet B
  H : Jet B
  fact : part f = mult (mult P Q) H
  pr : P.x = 0
  qr : Q.x = 0
  p1 : r P.y = P.y
  q1 : r Q.y = Q.y
  const : r H.x = H.x
  mul : ∀ u v, r (u*v) = r u*r v

theorem grade_two {r : B →+ B} {f : ℕ → B} (T : ProductData r f) :
    f 0 = 0 ∧ f 1 = 0 ∧ f 2 = T.P.y*T.Q.y*T.H.x := by
  have h := T.fact
  simpa [part, mult, T.pr,T.qr,Jet.mk.injEq] using h

theorem grade_fixed {r : B →+ B} {f : ℕ → B} (T : ProductData r f) :
    ∀ i < 3, r (f i) = f i := by
  obtain ⟨a,b,c⟩ := grade_two T
  intro i h
  match i with
  | 0 => rw [a, map_zero]
  | 1 => rw [b, map_zero]
  | 2 => rw [c,T.mul,T.mul,T.p1,T.q1,T.const]
  | _+3 => omega

end Cross
