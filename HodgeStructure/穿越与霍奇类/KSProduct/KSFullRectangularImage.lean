import KSFullCocycleRowsTwo

namespace KSRectangular
open CategoryTheory KSCocycleRows KSCarrier
open scoped Matrix Manifold ContDiff
noncomputable section

open CochainComplex.HomComplex
open DerivedCategory (Q)
open scoped KSSite KSOctet
abbrev Total := CochainComplex KSOctet.Sheaves ℤ
abbrev Ambient := DerivedCategory KSOctet.Sheaves

variable (F : Row ⥤ Total) [F.CommShift ℤ] {U : Objects Row} (e : Input U)

def image (U : Objects Row) : Objects Ambient where
  root := Q.obj (F.obj U.root)
  west i := Q.obj (F.obj (U.west i))
  center p := Q.obj (F.obj (U.center p))
  east j := Q.obj (F.obj (U.east j))
  finish := Q.obj (F.obj U.finish)

def routes : Arrows (image F U) where
  α i := KSTotalLaw.moved F (e.α i)
  β p i := KSTotalLaw.moved F (e.β p i)
  γ p j := KSTotalLaw.moved F (e.γ p j)
  δ j := KSTotalLaw.moved F (e.δ j)

theorem coherent (z : KSTotalLaw.compatible F) (h : pairedUp e) :
    paired (routes F e) := by
  refine ⟨?_,?_,?_⟩
  · intro p
    exact KSTotalLaw.equality F z (e.α false) (e.β p false) (e.α true) (e.β p true) (h.1 p)
  · intro i j
    exact KSTotalLaw.equality F z (e.β false i) (e.γ false j)
      (e.β true i) (e.γ true j) (h.2.1 i j)
  intro p
  exact KSTotalLaw.equality F z (e.γ p false) (e.δ false)
    (e.γ p true) (e.δ true) (h.2.2 p)

theorem inner (z : KSTotalLaw.compatible F) (h : pairedUp e) (b : Bool) :
    signed (routes F e) b :=
  KSCarrier.cancel _ (coherent F e z h) b

end
end KSRectangular