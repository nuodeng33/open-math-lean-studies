import KSFullNetworkOuter

namespace KSNetwork
open KSTranslate
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period)
open KSRegular (Model simple each)
open KSChannel (beginAt endAt input mid output)
open KSBlock (singleBar stage defaultD)
open KSRidge (R B P C Diagram r left right last)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]
variable (s t : Fin 6)

open KSPlane (Lift grid)
open KSSheet (matchAll)
variable (k : Fin 6) (b i j p : Bool) (L : Diagram X Y Z)

variable [FiniteDimensional ℂ X] [FiniteDimensional ℂ Z]
    {U U' : KSDeck.System X} {W W' : KSDeck.System Z}
    (T : Lift U) (T' : Lift U') (S : Lift W) (S' : Lift W')

omit [Module ℂ Y] in
theorem crossing {f g : (grid (X →ₗ[ℂ] Z)).Total}
    (h : KSRidge.joins s t L k b i j (T'.hom S) f g)
    (a : KSArrow.slotAt s i=KSArrow.slotAt k b)
    (c : KSArrow.slotAt k (!b)=KSArrow.slotAt t j)
    (m : matchAll T' s k T) (n : matchAll S' k t S)
    (w : KSFactors.pass b T' S) :
    pair (simple (B X)) (each Period (singleBar Z)) (input X) (output Z)
      (left X i) (right s t Z j)
      (incoming i T) (rebase s t (outgoing j S')) (L.path i j false) (L.path i j true) :=
  choose (U:=U'.hom W) (P:=f) (Q:=g) (K:=KSRidge.here s k)
    h (KSFlow.across s t k b (T'.hom S)) (fun _ => KSLaws.between s t k b (T'.hom S))
    (fun H => KSTransition.across s t k i j b H a c m n w)

def products (N : Nodes X Y Z) :=
  (∀ p, pair (simple R) (simple (P Y)) beginAt (mid Y) r (fun _ => defaultD Y)
    source (N.center p) (L.start p false) (L.start p true)) ∧
  (∀ i j, pair (simple (B X)) (each Period (singleBar Z)) (input X) (output Z)
    (left X i) (right s t Z j) (N.west i) (N.east j) (L.path i j false) (L.path i j true)) ∧
  (∀ p, pair (simple (P Y)) (each Γ stage) (mid Y) endAt (fun _ => defaultD Y) (last s t)
    (N.center p) (rebase s t target) (L.close p false) (L.close p true))

end
end KSNetwork