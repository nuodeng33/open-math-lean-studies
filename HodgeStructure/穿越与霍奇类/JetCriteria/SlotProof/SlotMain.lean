import SlotWindow
import SlotRange
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Finset Polynomial Matrix
namespace Slot

/-- At a given slot count the ambient algebra is not assumed finite
dimensional. Realization is a unital algebra homomorphism. Only elements
in its kernel compressed to one chosen corner are required to be nilpotent. -/
structure Sample (A : Type*) [Ring A] [Algebra ℚ A] (m : ℕ) where
  realize : A →ₐ[ℚ] Matrix (Fin m) (Fin m) ℚ
  lo : A
  hi : A
  error : A
  u : A
  v : A
  front : A
  back : A
  loIdem : lo*lo=lo
  hiIdem : hi*hi=hi
  side : hi*lo=0
  fromCut : u*((1-lo)*(1-hi))=u
  toCut : ((1-lo)*(1-hi))*v=v
  fromError : error*u=u
  toError : v*error=v
  formula : back*front=(1-lo)*(1-hi)+v*u
  localNil : ∀ y : A, realize y = 0 → ∃ e : ℕ, (error*y*error)^e=0

variable {J : Type*} [Fintype J] {I : J → Type*}
    [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    {A : ℕ → Type*} [∀ r, Ring (A r)] [∀ r, Algebra ℚ (A r)] {m : ℕ → ℕ}

/-- One slot count in a uniform finite window admits a left inverse in the
original algebra. The full realized determinant is linked to the compressed
polynomial blocks without requiring equality of the underlying dimensions. -/
theorem joint {q n : ℕ} (M : ∀ j, Matrix (I j) (I j) ℚ[X])
    (H : ∀ l, ∃ j, Even q n j (M l) ∨ Odd q n j (M l))
    (budget : ∑ j, Fintype.card (I j) ≤ (n+1)*2^(2*q)) (start : ℕ)
    (S : ∀ r, Sample (A r) (m r))
    (factor : ∀ r, start ≤ r → ∃ c : ℚ,
      (∏ j, ((evalRingHom (r:ℚ)).mapMatrix (M j)).det) =
      c*(1+(S r).realize (S r).v * (S r).realize (S r).u).det) :
    ∃ r : ℕ, start ≤ r ∧ r ≤ start+(q+2)*((n+1)*2^(2*q)) ∧
      ∃ L : A r, L * (S r).front = (1-(S r).lo)*(1-(S r).hi) := by
  obtain ⟨r,hr,hr',hne⟩ := commonCut M H budget start
  refine ⟨r,hr,hr',?_⟩
  let D := S r
  apply split D.realize D.loIdem D.hiIdem D.side D.fromCut D.toCut
    D.fromError D.toError D.formula D.localNil
  obtain ⟨c,hc⟩ := factor r hr
  have hu : IsUnit (1+D.realize D.v * D.realize D.u).det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    rw [hz,mul_zero] at hc
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hne j) hc
  exact ⟨_, Matrix.nonsing_inv_mul _ hu⟩

end Slot
