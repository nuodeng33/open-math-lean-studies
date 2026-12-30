import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace KSFinal
namespace ClassSchedule

variable {R P : Type*} [CommRing R] [AddCommGroup P] {d : ℕ}

/-- Balanced line powers before removing `d` trivial copies. -/
def block (d : ℕ) (l : R) (q r : ℕ) : R :=
  ((2 * d - r : ℕ) : R) * l ^ q + (r : R) * l ^ (q + 1)

/-- Integral virtual background, defined also on non-reduced test spaces. -/
def base (d : ℕ) (l : R) (m : ℕ) : R :=
  block d l (m / (2 * d)) (m % (2 * d)) - (d : R)

/-- `G` means that the class admits a generated bundle representative.
The geometric operations below are hypotheses.
The last two use complementary bundles of rank `d`. -/
structure Rules (R P : Type*) [CommRing R] [AddCommGroup P] (d : ℕ) where
  pos : 0 < d
  l : R
  h : P
  rk : R →+* ℤ
  det : R →+ P
  G : R → Prop
  line : rk l = 1
  linePow : ∀ i : ℕ, det (l ^ i) = i • h
  zero : G 0
  one : G 1
  add : ∀ {x y : R}, G x → G y → G (x + y)
  twist : ∀ {x : R} (_ : G x) (k : ℕ), G (l ^ k * x)
  koszul : ∀ k : ℕ, (1 - l ^ k) ^ (d + 1) = 0
  resolve : ∀ x : R, ∃ (k : ℕ) (p q : R), G p ∧ G q ∧ l ^ k * x = p - q
  remove : ∀ {p : R} {n : ℕ}, G p → rk p = (d : ℤ) + n → G (p - (n : R))
  dual : ∀ {q : R}, G q → rk q = (d : ℤ) →
    ∃ t : ℕ, ∀ k ≥ t, ∀ r < 2 * d, G (block d l k r - q)
  wedge : ∀ {q : R} {b : ℕ}, G q → rk q = (d : ℤ) → det q = b • h →
    ∀ k ≥ b, ∀ r < 2 * d, G (block d l k r - q)

theorem two_d_pos (A : Rules R P d) : 0 < 2 * d := by
  have := A.pos
  omega

theorem residue_lt (A : Rules R P d) (m : ℕ) : m % (2 * d) < 2 * d :=
  Nat.mod_lt _ (two_d_pos A)

end ClassSchedule
end KSFinal
