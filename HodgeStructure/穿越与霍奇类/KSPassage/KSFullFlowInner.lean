import KSFullFlowOuter

namespace KSFlow
open KSWeighted KSSlot KSChannel
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSPlane (Lift grid reset nerve)
open KSBlock (data defaultD)
open KSSingle (move)
open KSLevel (Hom Weight)
open KSRidge (Diagram left right r last pre post pairHom betweenCharts)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]

variable [FiniteDimensional ℂ X] [FiniteDimensional ℂ Z] (s t : Fin 6)
    (L : Diagram X Y Z) (k : Fin 6) (b i j : Bool)
    {U : KSDeck.System (X →ₗ[ℂ] Z)} (T : Lift U) {P Q : (grid (X →ₗ[ℂ] Z)).Total}

theorem pairLegal : allowed (input X) (output Z) (pairHom b T) := by
  intro z J e
  exact KSLevel.mapColumns fun a c => KSRadial.homotopy
    (reset (KSBlock.joint b a c) z) T _ (KSSlot.simple _) (KSRadial.crossing _ b) e

theorem across :
    allowed (input X) (output Z)
      (fun z l => betweenCharts s t k (pairHom b T (move s k z) l)) := by
  intro z J e
  have u := pairLegal b T (move s k z) J e
  exact ((expanded k t).comp (u.comp (summed s k))).equal (by decide)

omit [Module ℂ Y] in
theorem join (h : KSRidge.joins s t L k b i j T P Q) :
    related (input X) (output Z) (left X i) (right s t Z j)
      (L.path i j false) (L.path i j true) :=
  lift (U:=U) (P:=P) (Q:=Q) (K:=KSRidge.here s k) h (across s t k b T)

end
end KSFlow