import KSFullFlowFamilies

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

variable [FiniteDimensional ℂ Y] (s t : Fin 6) (L : Diagram X Y Z)
  (p : Bool)

section
variable {U : KSDeck.System Y} (T : Lift U) {P Q : (grid Y).Total}

theorem preLegal : allowed beginAt (mid Y) (pre T) := by
  intro z J e
  exact KSLevel.mapOut (fun m => KSRadial.homotopy (reset m z) T m
    (KSSlot.double _ _) (KSRadial.initial _) e)

omit [Module ℂ X] [Module ℂ Z] in
theorem opening (h : KSRidge.begins s L p T P Q) :
    related beginAt (mid Y) r (fun _ => defaultD Y) (L.start p false) (L.start p true) :=
  lift (U:=U) (P:=P) (Q:=Q) (K:=KSPorts.onSupport s) h (preLegal T)
end

section
variable {U : KSDeck.System (Y →ₗ[ℂ] ℂ)} (T : Lift U) {P Q : (grid (Y →ₗ[ℂ] ℂ)).Total}

theorem postLegal :
    allowed (mid Y) endAt (fun z l => (post T (move s t z) l).comp (KSRecode.switch s t)) := by
  intro z J e
  have u : Hom (mid Y) endAt 1 (post T (move s t z) J) :=
    KSLevel.mapIn fun m => KSRadial.homotopy (reset m (move s t z)) T m
      (baseCompatible _) (KSRadial.terminal _) e
  exact (u.comp (recodes s t _)).equal (zero_add _)

omit [Module ℂ X] [Module ℂ Z] in
theorem closing (h : KSRidge.ends s t L p T P Q) :
    related (mid Y) endAt (fun _ => defaultD Y) (last s t) (L.close p false) (L.close p true) :=
  lift (U:=U) (P:=P) (Q:=Q) (K:=KSRidge.here s t) h (postLegal s t T)
end

end
end KSFlow