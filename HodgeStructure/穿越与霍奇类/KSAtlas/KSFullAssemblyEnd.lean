import KSFullAssemblyBegin

namespace KSAssembly
open KSBlock KSKoszul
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

open KSSplice (firstMap lastMap cross)
open KSPlane (grid Lift)
open KSInflate (read)
variable [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]

open KSLane (into intoTest intoEqual)
variable {U : KSDeck.System (X →ₗ[ℂ] ℂ)}
  (T : Lift U) (P Q : (grid (X →ₗ[ℂ] ℂ)).Total)

def finish (k : Fin 6) :=
  (∀ z, KSDeck.planeMap k z ∈ KSDeck.surface k →
    ¬KSLane.null (defaultD X) (KSLane.product (doubleD z)) (exiting z T P) ∧
    ¬KSLane.null (defaultD X) (KSLane.product (doubleD z)) (exiting z T Q)) ∧
  (∃ H : (grid (X →ₗ[ℂ] ℂ)).Total,
      (grid (X →ₗ[ℂ] ℂ)).hom 3 H ∧ (KSPlane.nerve U.data).cech.D H=P-Q ∧
      ∀ z, KSLane.between (defaultD X) (KSLane.product (doubleD z))
        (exiting z T P) (exiting z T Q)
        (into (fun m => (lastMap (reset m z) X).realizes 4 (data z T H m))))

theorem finishAt (k : Fin 6) (h : KSReadout.toDouble T P Q) : finish T P Q k :=
  ⟨fun z => detectOut z T P Q h k,sameOut T P Q h⟩

end
end KSAssembly