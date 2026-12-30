import KSFullBlockSource

namespace KSBlock
open KSKoszul KSSplice
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (Γ V)
open KSPlane (reset)
open KSSeed (Period)
open KSSingle (coords mark)
open KSLane (signed total)
variable {X Y Z A : Type} [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
variable (z : V) (b : Bool)

open KSPlane (grid Lift)
open KSInflate (read)
variable [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]

open KSLane (into intoTest intoEqual)
variable {U : KSDeck.System (X →ₗ[ℂ] ℂ)}
  (T : Lift U) (P Q : (grid (X →ₗ[ℂ] ℂ)).Total)

def exiting := into (late z (data z T P))

theorem detectOut (h : KSReadout.toDouble T P Q) (k : Fin 6)
    (s : KSDeck.planeMap k z ∈ KSDeck.surface k) :
    ¬KSLane.null (defaultD X) (KSLane.product (doubleD z)) (exiting z T P) ∧
    ¬KSLane.null (defaultD X) (KSLane.product (doubleD z)) (exiting z T Q) := by
  obtain ⟨m,r,_⟩ := (KSPlane.one k z).mp s
  exact ⟨fun t => h.1.2 m _ r ((intoTest _ _ _).mp t m),
    fun t => h.2.1.2 m _ r ((intoTest _ _ _).mp t m)⟩

theorem sameOut (h : KSReadout.toDouble T P Q) :
    ∃ H : (grid (X →ₗ[ℂ] ℂ)).Total,
      (grid (X →ₗ[ℂ] ℂ)).hom 3 H ∧ (KSPlane.nerve U.data).cech.D H=P-Q ∧
      ∀ z, KSLane.between (defaultD X) (KSLane.product (doubleD z))
        (exiting z T P) (exiting z T Q)
        (into (fun m => (lastMap (reset m z) X).realizes 4 (data z T H m))) := by
  obtain ⟨H,e,u,_,_,r⟩ := h.2.2
  exact ⟨H,e,u,fun z => intoEqual _ _ _ _ _ (fun m => r m (reset m z))⟩

end
end KSBlock