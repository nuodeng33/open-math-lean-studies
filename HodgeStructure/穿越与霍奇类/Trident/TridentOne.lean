import TridentLift
import TridentOrdinary
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Subgroup.Basic

namespace Cross
variable {I K B : Type*} [AddCommGroup K] [CommRing B]
  {C : ℕ → Type*} [∀ i, Zero (C i)]
  {L : Layers K B C} (D : Cuts L)

structure Series (I : Type*) where
  l : I → Row
  m : I → Row
  n : I → Star

def values (s d : ℤ) (w : Series I) : I → ℚ :=
  fun i => xi s d (w.l i) (w.m i) (w.n i)

def diff (s d : ℤ) (w : Series I) : I → ℚ :=
  fun i => (phi s (w.l i) (w.n i) : ℚ)*divH s d (w.m i) -
    (divH s d (w.l i) : ℚ)*phi s (w.m i) (w.n i)

theorem all_scaled (s d : ℤ) (w : Series I) :
    (fun i => (s : ℚ) * values s d w i) = diff s d w := by
  funext i
  simp only [values, diff, ← Int.cast_mul, xi_scaled, Int.cast_sub]

theorem one_cycle {s d : ℤ} (hs : s ≠ 0) (j : Bool)
    (x : K) (w : Series I) (reg : B → I → ℚ) (q : I → ℚ)
    (free : ∀ i < 3, Function.Injective (L.rat i))
    (T : ProductData D.r (fun i => L.ch i (anchored D x)))
    (H : ∀ i, point s d j ^ 2 * reg (delta D.p D.q D.r (L.ch 3 x)) i =
      measure s d j (w.l i) (w.m i) (w.n i) (q i)) :
    ∃ z : C 3, reg (L.rat 3 z) = values s d w ∧
      (fun i => (s : ℚ) * reg (L.rat 3 z) i) = diff s d w := by
  obtain ⟨z,hz⟩ := anchored_integral D x free T
  have hz' : reg (L.rat 3 z) = values s d w := by
    rw [hz]
    funext i
    exact recover_ordinary hs j _ _ _ _ _ (H i)
  exact ⟨z,hz',by rw [hz',all_scaled]⟩

end Cross
