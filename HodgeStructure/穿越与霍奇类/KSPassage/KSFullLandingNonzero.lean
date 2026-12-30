import KSFullLandingAgreement

namespace KSLanding
open KSJet KSSheaf
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSRidge (Diagram here)
open KSPorts (onSupport)
open KSNetwork (Nodes)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z] {s t : Fin 6} {L : Diagram X Y Z} {N : Nodes X Y Z}
    (h : diagram s t L)

variable (z : V) [HasDerivedCategory.{1} (Cat z)]

variable (k : Bool → Bool → Fin 6) (w : KSVisible.allProducts s t L k)
include w

theorem openingNonzero (g : onSupport s z) (p i : Bool) : opening h z p i ≠ 0 :=
  KSJet.nonzero (enters i) middle source
    (a h i) (h.1.1.1 i) (b h p i) (h.1.1.2.1 p i) z
    KSBlade.root (w.1 p i z g)

theorem crossingNonzero (i j : Bool) (g : here s (k i j) z) (p : Bool) :
    crossing h z i j p ≠ 0 :=
  KSJet.nonzero middle (leaves s t j) (enters i)
    (b h p i) (h.1.1.2.1 p i) (c h p j) (h.1.1.2.2.1 p j) z
    (KSBlade.left X) (w.2.1 i j p z g)

theorem closingNonzero (g : here s t z) (p j : Bool) : closing h z p j ≠ 0 :=
  KSJet.nonzero (leaves s t j) (target s t) middle
    (c h p j) (h.1.1.2.2.1 p j) (d h j) (h.1.1.2.2.2 j) z
    (KSBlade.center Y) (w.2.2 p j z g)

end
end KSLanding