import KSFullSquaresCancellations

namespace KSSquares
open CategoryTheory CategoryTheory.Preadditive
open scoped Matrix Manifold ContDiff
noncomputable section

open KSCarrier (Objects Arrows)
open KSConvey (Ambient)
open KSSegment (Split concentrated part)
open KSUntie (family)
open KSPresent (fullLeft fullRight)
open KSTag (Position)
open scoped KSSite
variable {A B C B' : Ambient} {U : Objects Ambient}

variable (a : Layout U) (x : Arrows U) (flip : Bool)

def allPairs :=
  (∀ p, cancels a.root (a.west false) (a.west true) (a.center p)
    (x.α false) (if flip && p then -x.β p false else x.β p false)
    (-x.α true) (if flip && p then -x.β p true else x.β p true)) ∧
  (∀ i j, cancels (a.west i) (a.center false) (a.center true) (a.east j)
    (x.β false i) (x.γ false j)
    (if flip then -x.β true i else x.β true i)
    (if flip then x.γ true j else -x.γ true j)) ∧
  ∀ p, cancels (a.center p) (a.east false) (a.east true) a.finish
    (if (!flip) && p then -x.γ p false else x.γ p false) (x.δ false)
    (if (!flip) && p then -x.γ p true else x.γ p true) (-x.δ true)

theorem splitEquations (h : KSCarrier.verified x) :
    allPairs a x flip := by
  obtain ⟨r,s,t⟩ := h.2.2.2 flip
  exact ⟨fun p => descent _ _ _ _ _ _ _ _ (r p),fun i j => descent _ _ _ _ _ _ _ _ (s i j),
    fun p => descent _ _ _ _ _ _ _ _ (t p)⟩

end
end KSSquares