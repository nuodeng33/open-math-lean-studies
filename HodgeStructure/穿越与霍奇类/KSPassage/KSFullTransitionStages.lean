import KSFullTransitionStart

namespace KSTransition
open KSTranslate
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSPlane (Lift Δ)
open KSSingle (transfer move)
open KSSeed (Period)
open KSRecode (switch summed expanded)
open KSSheet (matchAll)
open KSArrow (slotAt)
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {U U' : KSDeck.System X} {W W' : KSDeck.System Y}
    (s t k : Fin 6) (i j b : Bool)

open KSBlock (depends)
open KSUnary (Word)
open KSKoszul (Box)
open KSEquiv (family)
variable [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]
    {T : Lift U} {T' : Lift U'} {S : Lift W}

omit [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y] in
theorem pass (h : matchAll T' s t T)
    (F : Γ → V → Word → Box (X →ₗ[ℂ] Y))
    (u : KSFactors.absorbs j T' S F)
    (v : ∀ z, depends j (family F z)) :
    intertwines (middle T) (rebase s t (outgoing j S))
      (fun z => (KSLane.into (KSBlock.receives (move s t z) j (family F (move s t z)))).comp
        (switch s t)) :=
  (central s t h).comp (transport s t (KSEquiv.second j T' S F u v))

theorem last (H : (KSPlane.grid (X →ₗ[ℂ] ℂ)).Total) (h : matchAll T' s t T)
    (a : KSFactors.arrive T') :
    intertwines (middle T) (rebase s t target)
      (fun z => (KSRidge.post (KSPush.dual T') (move s t z) H).comp (switch s t)) :=
  (central s t h).comp (transport s t (KSEquiv.tail T' a H))

end
end KSTransition