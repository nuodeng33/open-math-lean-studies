import KSFullUntieRejoin

namespace KSUntie
open KSOuter KSSeed KSVeil
open scoped Matrix Manifold ContDiff
noncomputable section

open KSTag (lhs rhs)
open Atlas (Multiplier)
open KSDeck (planeMap V)
open KSTurning (pull)
open KSCarrier (Arrows)
open KSPhysical (Effective)
open KSLocal (Reflection)

def first (b : Bool) := if b then 5 else (4:Fin 6)
def twistFor (b : Bool) := pull b (first b) (separate b)

def family (b : Bool) :=
  if b then KSPhysical.backward (twistFor true) (before true)
  else KSPhysical.forward (twistFor false) (before false)

def holds (b : Bool) (x : Arrows (family b)) :=
  if b then Effective (twistFor true) 5 4 KSVisible.swap x
  else Effective (twistFor false) 4 5 Reflection.which x

theorem actual :
    (∀ a x, (separate false).value (lhs a) (lhs x)*(separate true).value (rhs a) (rhs x) =
      multiplier.value a x) ∧ (∀ b, ∃ z, holds b z) := by
  obtain ⟨D,_⟩ := KSLineage.all.1
  refine ⟨joined,?_⟩
  intro b
  cases b
  · exact KSPhysical.positive (twistFor false) (D false)
  exact KSPhysical.negative (twistFor true) (D true)

end
end KSUntie