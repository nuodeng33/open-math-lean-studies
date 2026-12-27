module

public import PolygonXC.GlobalLift

/-!
# The global implication from strict lower chains

The extension obtained here works for any nonempty finite planar list. In particular it
does not require cyclic order, a general position assumption, or even distinct points.
-/

@[expose] public section

set_option autoImplicit false

open scoped EuclideanGeometry
open PolygonExtensionComplexity

namespace PolygonXC

/-- The additive cost consists of one offset per chain, three coordinates for vertical
supports, and one inequality to make the extension bounded. -/
theorem formulation_of_chainBound (C : ℝ) (hC : 0 < C) (h : ChainBound C)
    (n : ℕ) (hn : 0 < n) (p : Fin n → ℝ²) :
    ∃ m : ℕ, HasExtendedFormulation (convexHull ℝ (Set.range p)) m ∧
      (m : ℝ) ≤ 2 * C * Real.sqrt (n : ℝ) + 6 := by
  obtain ⟨r, U, hr, hnn, htest⟩ :=
    affineWidth_of_chainBound hC h hn (fun i ↦ p i 0) (fun i ↦ p i 1)
  refine ⟨r + 1, formulation_of_affineWidth hn p U hnn htest, ?_⟩
  push_cast
  linarith

/-- The chain bound implies the square-root bound in the original formulation, even
without the convex-polygon hypothesis on the list of points. -/
theorem extensionComplexity_le_of_chainBound (C : ℝ) (hC : 0 < C) (h : ChainBound C)
    (n : ℕ) (hn : 3 ≤ n) (p : Fin n → ℝ²) :
    (extensionComplexity (convexHull ℝ (Set.range p)) : ℝ) ≤
      (2 * C + 6) * Real.sqrt (n : ℝ) := by
  have hn' : 1 ≤ n := le_trans (by decide : 1 ≤ (3 : ℕ)) hn
  obtain ⟨m, hm, hsize⟩ := formulation_of_chainBound C hC h n hn' p
  have hs : 1 ≤ Real.sqrt (n : ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by exact_mod_cast hn')
  calc
    _ ≤ (m : ℝ) := by exact_mod_cast extensionComplexity_le hm
    _ ≤ 2 * C * Real.sqrt (n : ℝ) + 6 := hsize
    _ ≤ _ := by linarith

end PolygonXC
