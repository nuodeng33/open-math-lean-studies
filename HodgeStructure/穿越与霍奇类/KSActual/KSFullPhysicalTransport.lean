import KSFullPhysicalBackward

namespace KSPhysical
open CategoryTheory KSSite KSDetection
open scoped Matrix Manifold ContDiff
noncomputable section

open KSTurning (Twist)
open KSConvey (Ambient vertex scale)
open KSCarrier (Objects Arrows Relabel)
open KSRealign (stage stable bundle)

open KSCarrier (carry opening crossing closing verified)
open KSMoved (along singleAt)
open KSProbe (seen)
variable {τ : Twist} {s t : Fin 6} {k : Bool → Bool → Fin 6}
    {U W : Objects Ambient} (f : Relabel U W) (x : Arrows U)

structure Effective (τ : Twist) (s t : Fin 6) (k : Bool → Bool → Fin 6)
    {U : Objects Ambient} (x : Arrows U) : Prop where
  law : verified x
  paths : along τ s t k x
  singles : singleAt τ s t x

theorem transportPairs (h : along τ s t k x) : along τ s t k (carry f x) := by
  refine ⟨?_,?_,?_⟩
  · intro p r i y
    rw [KSCarrier.first,KSProbe.along]
    exact h.1 p r i y
  · intro p i j r y
    rw [KSCarrier.middle,KSProbe.along]
    exact h.2.1 p i j r y
  intro p r j y
  rw [KSCarrier.last,KSProbe.along]
  exact h.2.2 p r j y

theorem transportSingles (h : singleAt τ s t x) : singleAt τ s t (carry f x) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro p i y
    exact (KSProbe.along s p f.root (f.west i) (x.α i)).mpr (h.1 p i y)
  · intro p r i y
    exact (KSProbe.along s p (f.west i) (f.center r) (x.β r i)).mpr (h.2.1 p r i y)
  · intro p r j y
    exact (KSProbe.along s p (f.center r) (f.east j) (x.γ r j)).mpr (h.2.2.1 p r j y)
  intro p j y
  exact (KSProbe.along s p (f.east j) f.finish (x.δ j)).mpr (h.2.2.2 p j y)

theorem through (h : Effective τ s t k x) : Effective τ s t k (carry f x) :=
  ⟨KSCarrier.transfer f x h.law,transportPairs f x h.paths,transportSingles f x h.singles⟩

end
end KSPhysical