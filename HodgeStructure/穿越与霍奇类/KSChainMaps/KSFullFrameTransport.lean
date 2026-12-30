import KSFullFrameAction

namespace KSFrame
open KSKoszul KSUnary
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (Γ V)
open KSPlane (Δ Lift)
open KSSingle (coords)
open KSShift (one two plain)
open KSAction (compatible slide)
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  (z : V) (b : Bool) (a : Δ)

variable (e : A ≃ₗ[ℂ] A) (d : B ≃ₗ[ℂ] B)

theorem sourceNatural (H : Both A) (x : Both ℂ) :
    e (sourceMap H x) = sourceMap (atBoth e H) x := by
  change e (sourceMap H x) = sourceMap (fun i j => e (H i j)) x
  simp [sourceMap,action,testRow,unwhole,uninner,restore,revertRow,parity,
    map_smul,Fin.sum_univ_four]

theorem moved (F : A →ₗ[ℂ] B) (x : A) :
    LinearEquiv.arrowCongr e d F (e x) = d (F x) := by
  rw [LinearEquiv.arrowCongr_apply,LinearEquiv.symm_apply_apply]

theorem targetNatural (H : Both (A →ₗ[ℂ] ℂ)) (x : A) :
    targetMap H x =
    targetMap (atBoth (LinearEquiv.arrowCongr e (LinearEquiv.refl ℂ ℂ)) H) (e x) :=
  funext fun i => funext fun j => (moved e (LinearEquiv.refl ℂ ℂ) (H i j) x).symm

theorem middleNatural (H : Both (A →ₗ[ℂ] B)) (x : Box A) :
    atBox d (middleMap H x) =
      middleMap (atBoth (LinearEquiv.arrowCongr e d) H) (atBox e x) := by
  funext j
  change d (middleMap H x j) =
    middleMap (fun a c => LinearEquiv.arrowCongr e d (H a c)) (fun i => e (x i)) j
  fin_cases j <;>
    simp [middleMap,assemble,restore,parity,Fin.sum_univ_four]

theorem choosing {X : Type} [AddCommGroup X] [Module ℂ X] (W : X ≃ₗ[ℂ] X) (H : Both X) :
    KSOperator.choose b (atBoth W H) = atBoth W (KSOperator.choose b H) :=
  (KSPush.spreadChosen W b H).symm

end
end KSFrame