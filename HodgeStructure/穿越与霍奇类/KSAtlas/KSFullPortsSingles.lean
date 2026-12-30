import KSFullPortsSwitch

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

variable (s t : Fin 6) (b c : Bool) (z : V) (X : Type) [AddCommGroup X] [Module ℂ X]

theorem incoming (h : slotAt s b=slotAt t c) :
    Admissible (total (oneD z b X)) (total (oneD (move s t z) c X))
      (summed s t Period) (summed t s Period) := by
  refine ⟨?_,fun x => DFunLike.congr_fun (sumBack t s) x,
    fun x => DFunLike.congr_fun (sumBack s t) x⟩
  have g : (total (oneD (move s t z) c X)).comp (summed s t Period) =
        (summed s t Period).comp (total (oneD z b X)) := by
    apply Finsupp.addHom_ext
    intro i x
    rw [AddMonoidHom.comp_apply,summed,totalAt,totalAt,AddMonoidHom.comp_apply,
      totalAt,totalAt,onNormal s t b c z X h i x]
  exact fun x => DFunLike.congr_fun g x

theorem outgoing (h : slotAt s b=slotAt t c) :
    Admissible (product (oneD z b X)) (product (oneD (move s t z) c X))
      (expanded s t Period) (expanded t s Period) := by
  refine ⟨?_,fun x => DFunLike.congr_fun (prodBack t s) x,
    fun x => DFunLike.congr_fun (prodBack s t) x⟩
  intro x
  funext i
  exact onNormal s t b c z X h i (x i)

theorem arrive (h : slotAt s b=slotAt t c) :
    Admissible (total (oneD (move s t z) c X)) (total (oneD z b X))
      (summed t s Period) (summed s t Period) :=
  (incoming s t b c z X h).reverse

end
end KSPorts