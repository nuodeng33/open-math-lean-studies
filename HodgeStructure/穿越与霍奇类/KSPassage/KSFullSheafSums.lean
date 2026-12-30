import KSFullSheafFamilies

namespace KSSheaf
open KSRegular KSSections
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period)
open KSBlock (singleBar stage defaultD)
open KSChannel (beginAt endAt input mid output)
open KSRidge (B C P R Diagram left right last r)
open KSLevel (Weight)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]
variable (s t : Fin 6) (i : Bool)

open KSPlane (Lift grid)
variable (k : Fin 6) (b p j : Bool) (L : Diagram X Y Z)

section
variable [FiniteDimensional ℂ Y]
  {U : KSDeck.System Y} (T : Lift U) {F G : (grid Y).Total}

omit [Module ℂ X] [Module ℂ Z] in
theorem beginning (h : KSRidge.begins s L p T F G) :
    family (simple R) (simple (P Y)) beginAt (mid Y) r (fun _ => defaultD Y)
      (L.start p false) (L.start p true) :=
  licensed (U:=U) (P:=F) (Q:=G) (K:=KSPorts.onSupport s) h
    (KSFlow.preLegal T) (fun _ => KSLaws.head T)
end

section
variable [FiniteDimensional ℂ Y]
  {U : KSDeck.System (Y →ₗ[ℂ] ℂ)} (T : Lift U) {F G : (grid (Y →ₗ[ℂ] ℂ)).Total}

omit [Module ℂ X] [Module ℂ Z] in
theorem ending (h : KSRidge.ends s t L p T F G) :
    family (simple (P Y)) (each Γ stage) (mid Y) endAt (fun _ => defaultD Y) (last s t)
      (L.close p false) (L.close p true) :=
  licensed (U:=U) (P:=F) (Q:=G) (K:=KSRidge.here s t) h
    (KSFlow.postLegal s t T) (fun _ => KSLaws.finish s t T)
end

section
variable [FiniteDimensional ℂ X] [FiniteDimensional ℂ Z]
  {U : KSDeck.System (X →ₗ[ℂ] Z)} (T : Lift U) {F G : (grid (X →ₗ[ℂ] Z)).Total}

omit [Module ℂ Y] in
theorem crossing (h : KSRidge.joins s t L k b i j T F G) :
    family (simple (B X)) (each Period (singleBar Z)) (input X) (output Z)
      (left X i) (right s t Z j) (L.path i j false) (L.path i j true) :=
  licensed (U:=U) (P:=F) (Q:=G) (K:=KSRidge.here s k) h
    (KSFlow.across s t k b T) (fun _ => KSLaws.between s t k b T)
end

end
end KSSheaf