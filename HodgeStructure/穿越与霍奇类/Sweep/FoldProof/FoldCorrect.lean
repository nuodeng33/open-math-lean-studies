import FoldRoot
import FoldRank

/-! Finite characteristic expressions and the correction to a
fixed-point integral. All topology is external. -/
namespace FoldCorrect
open FoldRoot
variable {I J R K : Type*} [Fintype I] [Fintype J] [CommRing R] [CommRing K]

def poly (c : J → R) (e : J → I → ℕ) (x : I → R) : R :=
  ∑ j, c j * ∏ i, x i ^ e j i

theorem applyPoly (S : R →+* R) (c : J → R) (e : J → I → ℕ)
    (y x : I → R) (hc : ∀ j, S (c j) = c j) (hy : ∀ i, S (y i) = x i) :
    S (poly c e y) = poly c e x := by
  simp only [poly,map_sum,map_mul,map_prod,map_pow,hc,hy]

structure Datum (I J R K : Type*) [Fintype I] [Fintype J] [CommRing R]
    [CommRing K] where
  S : R →+* R
  a : R
  b : R
  ab : b * a = 1
  fixed : S b = b
  q : Polynomial R
  commute : ∀ z, S (q.eval z) = q.eval (S z)
  x : I → R
  n : ℕ
  nil : ∀ i, x i ^ (n+1) = 0
  roots : ∀ i, S (x i) = root a q (x i)
  c : J → R
  e : J → I → ℕ
  scalars : ∀ j, S (c j) = c j
  integrate : R →+ K
  normal : R
  thom : ∀ z, integrate (S z * normal) = integrate z
  numerator : R
  expression : poly c e x * normal = numerator

variable (d : Datum I J R K)

def correction : R :=
  poly d.c d.e (fun i => inverseAt d.b d.q (d.x i) d.n)

theorem corrected :
    d.S (correction d) * d.normal = d.numerator := by
  unfold correction
  rw [applyPoly _ _ _ _ d.x d.scalars, d.expression]
  exact fun i => preimage d.a d.b d.ab d.q d.S d.fixed d.commute (d.x i) d.n
    (d.nil i) (d.roots i)

theorem integrate (v : R) :
    d.integrate (d.S v * d.numerator) = d.integrate (v * correction d) := by
  rw [← corrected d, ← mul_assoc, ← map_mul, d.thom]

variable {F T : Type*} [Fintype F]

/-- A fixed point table gives ordinary pairings after the same
correction in every test direction. -/
theorem extract (data : F → Datum I J R K) (restrict : T → F → R)
    (external : T → K) (localize : ∀ z, external z =
      ∑ f, (data f).integrate ((data f).S (restrict z f) * (data f).numerator)) :
    ∀ z, external z =
      ∑ f, (data f).integrate (restrict z f * correction (data f)) := by
  intro z
  rw [localize]
  exact Finset.sum_congr rfl fun f _ => integrate (data f) (restrict z f)

end FoldCorrect
