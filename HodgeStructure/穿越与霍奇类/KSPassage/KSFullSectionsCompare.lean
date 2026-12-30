import KSFullSectionsDifferential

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

variable {D : V → M →+ M} {L : V → N →+ N}
    {Q : Type} [AddCommGroup Q] [Module ℂ Q] {R : Model P} {R' : Model Q}
    {C : Weight P} {C' : Weight Q} {f : V → M →+ P} {g : V → P →+ N}
    {f' : V → M →+ Q} {g' : V → Q →+ N}
    (a : Complex S A D) (b : Complex T B L)
    (u : Map S R A C 1 f) (v : Map R T C B 1 g)
    (u' : Map S R' A C' 1 f') (v' : Map R' T C' B 1 g')

theorem homotopy {H : V → M →+ N} (t : Map S T A B 1 H)
    (q : ∀ z, KSLane.between (D z) (L z) ((g z).comp (f z)) ((g' z).comp (f' z)) (H z))
    (U : Open) (i : ℤ) :
    (boundary b U (i+1)).comp (send t U i) +
      (send t U (i+1)).comp (boundary a U i) =
    (send v U (i+1)).comp (send u U i) -
      (send v' U (i+1)).comp (send u' U i) := by
  apply LinearMap.ext
  intro s
  apply Subtype.ext
  funext x
  exact q x.val (s.val x)

end
end KSSections