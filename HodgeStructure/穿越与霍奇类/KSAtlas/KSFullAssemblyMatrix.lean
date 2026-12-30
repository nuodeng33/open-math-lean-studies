import KSFullAssemblyEnd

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

open KSLane (matrix matrixTest matrixEqual)
variable {U : KSDeck.System (X →ₗ[ℂ] Y)}
  (T : Lift U) (P Q : (grid (X →ₗ[ℂ] Y)).Total)

def mixed (k : Fin 6) :=
  (∀ z, KSDeck.planeMap k z ∈ KSDeck.surface k →
    ¬KSLane.null (total (oneD z b X)) (KSLane.product (oneD z (!b) Y)) (crossing z b T P) ∧
    ¬KSLane.null (total (oneD z b X)) (KSLane.product (oneD z (!b) Y)) (crossing z b T Q)) ∧
  (∃ H : (grid (X →ₗ[ℂ] Y)).Total,
      (grid (X →ₗ[ℂ] Y)).hom 3 H ∧ (KSPlane.nerve U.data).cech.D H=P-Q ∧
      ∀ z, KSLane.between (total (oneD z b X)) (KSLane.product (oneD z (!b) Y))
        (crossing z b T P) (crossing z b T Q)
        (matrix (fun i j =>
          (cross (reset (joint b i j) z) b).realizes 4 (data z T H (joint b i j)))))

theorem mixedAt (k : Fin 6) (h : KSReadout.through T b P Q) : mixed b T P Q k :=
  ⟨fun z => detectPair z b T P Q h k,samePair b T P Q h⟩

end
end KSAssembly