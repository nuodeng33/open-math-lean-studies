import KSFullGradedCancellation

namespace KSGraded
open KSChannel KSClasses
open scoped Matrix Manifold ContDiff
noncomputable section

open KSRidge (Diagram r left right last here)
open KSPorts (onSupport)
open KSDeck (V)
open KSBlock (defaultD)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] {s t : Fin 6} {L : Diagram X Y Z}

variable (h : Proper s t L)

def allEdges :=
  (∀ z, onSupport s z →
    (∀ i, ∃ l, induced (source z) (enters i z) (a h i z) l ≠ 0) ∧
    (∀ p i, ∃ l, induced (enters i z) center (b h p i z) l ≠ 0)) ∧
  (∀ z, here s t z →
    (∀ p j, ∃ l, induced center (leaves s t j z) (c h p j z) l ≠ 0) ∧
    (∀ j, ∃ l, induced (leaves s t j z) (target s t z) (d h j z) l ≠ 0))

theorem seen (u : Bool → Bool → Fin 6) (p : KSVisible.allProducts s t L u) :
    detected h u := by
  obtain ⟨q,v,r⟩ := p
  exact ⟨fun j i z e => detectsPair (source z) (enters i z) center
      (a h i z) (b h j i z) (q j i z e),
    fun i j p z e => detectsPair (enters i z) center (leaves s t j z)
      (b h p i z) (c h p j z) (v i j p z e),
    fun p j z e => detectsPair center (leaves s t j z) (target s t z)
      (c h p j z) (d h j z) (r p j z e)⟩

theorem each (e : KSVisible.singles s t L) : allEdges h := by
  constructor
  · intro z q
    obtain ⟨α,β⟩ := e.1 z q
    exact ⟨fun i => detects (source z) (enters i z) (a h i z) (α i),
      fun p i => detects (enters i z) center (b h p i z) (β p i)⟩
  intro z q
  obtain ⟨γ,δ⟩ := e.2 z q
  exact ⟨fun p j => detects center (leaves s t j z) (c h p j z) (γ p j),
    fun j => detects (leaves s t j z) (target s t z) (d h j z) (δ j)⟩

end
end KSGraded