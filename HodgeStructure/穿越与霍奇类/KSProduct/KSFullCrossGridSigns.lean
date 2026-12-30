import KSFullRectangularOuter

namespace KSCrossGrid
open CategoryTheory KSCocycleRows KSCarrier KSRectangular
open scoped Matrix Manifold ContDiff
noncomputable section

open CochainComplex.HomComplex
open KSOuter (Vertex)
open NineTable (Edge src dst)
open scoped KSSite KSOctet
variable {U V : Objects Row} (x : Input U) (y : Input V)

def signedInput (b : Bool) : Input U where
  α i := if i then -x.α i else x.α i
  β p i := if b && p then -x.β p i else x.β p i
  γ p j := if (!b) && p then -x.γ p j else x.γ p j
  δ j := if j then -x.δ j else x.δ j

variable (F : Row ⥤ Total) [F.CommShift ℤ]

theorem movedNeg {A B : Row} (f : Cocycle A B 1)
    (h : ∀ {P R : Row}, ∀ u : P ⟶ R, F.map (-u) = -F.map u) :
    KSTotalLaw.moved F (-f) = -KSTotalLaw.moved F f := by
  simp only [KSTotalLaw.moved,ShiftedHom.map,map_neg,h,Functor.map_neg,Preadditive.neg_comp]

def pairedSigned {U : Objects Ambient} (e : Arrows U) :=
  (∀ p, opening e p false + opening e p true=0) ∧
  (∀ i j, crossing e i j false + crossing e i j true=0) ∧
  (∀ p, closing e p false + closing e p true=0)

theorem cancellation (z : KSTotalLaw.compatible F)
    (h : ∀ {P R : Row}, ∀ u : P ⟶ R, F.map (-u) = -F.map u)
    (q : pairedUp x) (b : Bool) : pairedSigned (routes F (signedInput x b)) := by
  have a := inner F x z q b
  have m {P R : Row} (f : Cocycle P R 1) := movedNeg F f h
  refine ⟨?_,?_,?_⟩
  · intro p
    have w := a.1 p
    cases b <;> cases p <;> simpa [opening,routes,signedInput,m] using! w
  · intro i j
    have w := a.2.1 i j
    cases b <;> simpa [crossing,routes,signedInput,m] using! w
  intro p
  have w := a.2.2 p
  cases b <;> cases p <;> simpa [closing,routes,signedInput,m] using! w

end
end KSCrossGrid