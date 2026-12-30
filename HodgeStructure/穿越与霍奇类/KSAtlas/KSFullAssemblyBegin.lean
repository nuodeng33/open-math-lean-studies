import KSFullAssemblyReverse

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

open KSLane (out outTest outEqual)
variable {U : KSDeck.System X} (T : Lift U) (P Q : (grid X).Total)

def launch (k : Fin 6) :=
  (∀ z, KSDeck.planeMap k z ∈ KSDeck.surface k →
    ¬KSLane.null (total (doubleD z)) (defaultD X) (entering z T P) ∧
    ¬KSLane.null (total (doubleD z)) (defaultD X) (entering z T Q)) ∧
  (∃ H : (grid X).Total,
      (grid X).hom 3 H ∧ (KSPlane.nerve U.data).cech.D H=P-Q ∧
      ∀ z, KSLane.between (total (doubleD z)) (defaultD X)
        (entering z T P) (entering z T Q)
        (out (fun m => (firstMap (reset m z) X).realizes 4 (data z T H m))))

theorem launchAt (k : Fin 6) (h : KSReadout.fromDouble T P Q) : launch T P Q k :=
  ⟨fun z => detectIn z T P Q h k,sameIn T P Q h⟩

end
end KSAssembly