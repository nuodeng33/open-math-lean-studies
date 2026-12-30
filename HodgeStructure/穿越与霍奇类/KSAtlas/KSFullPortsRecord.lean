import KSFullPortsCrossing

namespace KSPorts
open KSLane KSRecode
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period)
open KSSingle (move)
open KSBlock (oneD defaultD)
open KSArrow (slotAt)
variable {A B M N : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup M] [AddCommGroup N]

open KSPlane (grid Lift nerve)
variable [Module ℂ M] [FiniteDimensional ℂ M] {U : KSDeck.System M}

def onSupport (k : Fin 6) (z : V) := KSDeck.planeMap k z ∈ KSDeck.surface k

theorem center (k : Fin 6) : onSupport k 0 := KSDeck.liftable _ KSDeck.planeZero

theorem base (s t : Fin 6) : move s t 0=0 := by
  have e : KSPatch.arrange 0 = 0 := by
    funext i
    fin_cases i <;> rfl
  have r := KSSingle.exchangeAdd s t (KSPatch.arrange 0) 0
  rw [add_zero,left_eq_add] at r
  rw [move,e,r,←e,KSPatch.unpackPackage]

variable (P Q : (grid M).Total)
    (D : V → A →+ A) (E : V → B →+ B)
    (K : V → Prop) (F G : V → A →+ B) (H : V → (grid M).Total → A →+ B)

def verified :=
  (∀ z, K z → ¬KSLane.null (D z) (E z) (F z) ∧ ¬KSLane.null (D z) (E z) (G z)) ∧
  ∃ J : (grid M).Total, (grid M).hom 3 J ∧ (nerve U.data).cech.D J=P-Q ∧
    ∀ z, between (D z) (E z) (F z) (G z) (H z J)

theorem difference (e : verified (U:=U) P Q D E K F G H) (z : V) :
    KSLane.null (D z) (E z) (F z-G z) := by
  obtain ⟨J,_,_,u⟩ := e.2
  exact ⟨H z J,fun x => (u z x).symm⟩

end
end KSPorts