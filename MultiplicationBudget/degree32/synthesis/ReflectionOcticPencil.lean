import Mathlib.Tactic

namespace MF25.ReflectionOcticPencil

variable {R : Type*} [CommRing R]

/-- The two minors record the unknowns scaled by D, even when D vanishes. -/
theorem minors (L1 L2 B1 B2 C1 C2 n x h : R)
    (h1 : L1 + B1*n + C1*x*(h+n) = 0) (h2 : L2 + B2*n + C2*x*(h+n) = 0) :
    let D := B1*C2 - B2*C1
    let N := C1*L2 - C2*L1
    let Z := L1*B2 - L2*B1
    N = D*n ∧ Z = D*x*(h+n) := by
  dsimp
  constructor
  · linear_combination C1*h2 - C2*h1
  · linear_combination B2*h1 - B1*h2

/-- Homogenizing the quadratic requires no division or nonvanishing assumptions. -/
theorem pencil_identity (L1 L2 B1 B2 C1 C2 n x h F : R)
    (h1 : L1 + B1*n + C1*x*(h+n) = 0) (h2 : L2 + B2*n + C2*x*(h+n) = 0)
    (he : (h+n)*(x^2 + 6*x + 6) = 4*F) :
    let D := B1*C2 - B2*C1
    let N := C1*L2 - C2*L1
    let Z := L1*B2 - L2*B1
    Z^2 + 6*Z*(h*D+N) + 6*(h*D+N)^2 - 4*F*D*(h*D+N) = 0 := by
  intro D N Z
  obtain ⟨hn, hz⟩ : N = D*n ∧ Z = D*x*(h+n) := minors L1 L2 B1 B2 C1 C2 n x h h1 h2
  rw [hn, hz]
  linear_combination D^2 * (h+n) * he

theorem product_nonzero {K : Type*} [Field K] (a f b g : K)
    (haf : a ≠ 0 ∨ f ≠ 0) (hbg : b ≠ 0 ∨ g ≠ 0) :
    a*b ≠ 0 ∨ a*g + b*f ≠ 0 ∨ f*g ≠ 0 := by
  by_cases ha : a = 0
  · have hf := haf.resolve_left (not_not.mpr ha)
    rcases hbg with hb | hg
    · exact Or.inr (Or.inl (by simpa [ha] using mul_ne_zero hb hf))
    · exact Or.inr (Or.inr (mul_ne_zero hf hg))
  by_cases hb : b = 0
  · have hg := hbg.resolve_left (not_not.mpr hb)
    exact Or.inr (Or.inl (by simpa [hb] using mul_ne_zero ha hg))
  exact Or.inl (mul_ne_zero ha hb)

#print axioms minors
#print axioms pencil_identity
#print axioms product_nonzero

end MF25.ReflectionOcticPencil
