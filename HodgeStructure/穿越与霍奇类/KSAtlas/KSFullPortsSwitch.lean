import KSFullPortsClasses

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

variable (s t : Fin 6)

theorem full (X : Type) [AddCommGroup X] :
    Admissible (defaultD X) (defaultD X) (switch s t) (switch t s) :=
  ⟨fun x => relation s t _ x,fun x => DFunLike.congr_fun (KSRecode.inverse t s) x,
    fun x => DFunLike.congr_fun (KSRecode.inverse s t) x⟩

theorem sumBack {I : Type} :
    (summed s t I).comp (summed (M:=M) t s I) = AddMonoidHom.id _ := by
  apply Finsupp.addHom_ext
  intro i x
  rw [AddMonoidHom.comp_apply,summed,summed,totalAt,totalAt]
  have r : switch s t (switch t s x)=x := DFunLike.congr_fun (KSRecode.inverse s t) x
  rw [r]
  rfl

theorem prodBack {I : Type} :
    (expanded s t I).comp (expanded (M:=M) t s I) = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro x
  funext i
  rw [AddMonoidHom.comp_apply,expanded,expanded,productAt,productAt]
  exact DFunLike.congr_fun (KSRecode.inverse s t) (x i)

variable (b c : Bool) (z : V) (X : Type) [AddCommGroup X] [Module ℂ X]

theorem onNormal (h : slotAt s b=slotAt t c) (i : Period) :
    chain (oneD z b X i) (oneD (move s t z) c X i) (switch s t) := by
  intro x
  rw [oneD,oneD,coordinate s t b c z h]
  exact relation s t _ _

end
end KSPorts