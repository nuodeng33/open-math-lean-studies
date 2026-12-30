import KSFullSectionsArrows

namespace KSSections
open Filter Topology KSRegular
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSLevel (Hom Weight)
open scoped Classical
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]

variable {U W Y : Open} {S : Model M} {T : Model N}
  {A : Weight M} {B : Weight N} {i j : ℤ}

structure Complex (S : Model M) (A : Weight M) (D : V → M →+ M) : Prop where
  analytic : Morph S S D
  graded : ∀ z, KSLevel.Complex A (D z)

variable {D : V → M →+ M} {E : V → N →+ N}
  (a : Complex S A D) (b : Complex T B E)

include a in
theorem moves : Map S S A A 1 D := ⟨a.analytic,fun z => (a.graded z).moves⟩

def boundary (U : Open) (i : ℤ) := send (moves a) U i

theorem square (U : Open) (i : ℤ) :
    (boundary a U (i+1)).comp (boundary a U i) = 0 := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  exact (a.graded x.val).closed (f.val x)

theorem commutes (h : U ≤ W) (f : degree W S A i) :
    restrict h (boundary a W i f) = boundary a U i (restrict h f) :=
  natural _ _ _

theorem odd {F : V → M →+ N} (p : Map S T A B 1 F)
    (v : ∀ z, KSLane.signed (D z) (E z) (F z)) (U : Open) (i : ℤ) :
    (boundary b U (i+1)).comp (send p U i) +
      (send p U (i+1)).comp (boundary a U i) = 0 := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  exact v x.val (f.val x)

end
end KSSections