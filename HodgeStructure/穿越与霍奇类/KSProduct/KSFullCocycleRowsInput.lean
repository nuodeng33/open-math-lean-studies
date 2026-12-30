import KSFullBoxMapFunctor

namespace KSCocycleRows
open CategoryTheory KSSite KSCarrier
open scoped Matrix Manifold ContDiff
noncomputable section

open CochainComplex.HomComplex
abbrev Row := CochainComplex KSSite.Sheaves ℤ


structure Input (U : Objects Row) where
  α : ∀ i, Cocycle U.root (U.west i) 1
  β : ∀ p i, Cocycle (U.west i) (U.center p) 1
  γ : ∀ p j, Cocycle (U.center p) (U.east j) 1
  δ : ∀ j, Cocycle (U.east j) U.finish 1

variable {A B C : Row}

def path (f : Cocycle A B 1) (g : Cocycle B C 1) :=
  CohomologyClass.mk (f.comp g (show (1:ℤ)+1=2 by decide))

def pairedUp {U : Objects Row} (x : Input U) :=
  (∀ p, path (x.α false) (x.β p false)=path (x.α true) (x.β p true)) ∧
  (∀ i j, path (x.β false i) (x.γ false j)=path (x.β true i) (x.γ true j)) ∧
  (∀ p, path (x.γ p false) (x.δ false)=path (x.γ p true) (x.δ true))

end
end KSCocycleRows