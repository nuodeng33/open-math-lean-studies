import KSFullLeadingColumn

namespace KSLeading
open KSKoszul KSUnary KSShift
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period)
open KSPlane (reset Lift)
open KSBlock (index residual)
open KSUniform (labels)
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

open KSSplice (leg)
open KSImplement (outgoing incoming)
open KSBar (augmentation unit)
open KSOperator (fromOne intoOne)
open KSHit (sees)
open KSWeighted (group)
variable {v : Word → Box (X →ₗ[ℂ] Y)}

theorem atInput (a : Bright v) (x : X) :
    augmentation (leg (outgoing 0) v (unit ![x,0,0,0])) = (v 0 3) x := by
  rw [leg,KSModel.Tensor.evaluate _ 2 (ordered a)]
  change fromOne (KSShift.columns v 0 0) ![x,0,0,0]=_
  simp [fromOne,Fin.sum_univ_four,revertRow,KSShift.columns,KSOperator.sheet,horizontal]

theorem atOutput (a : Bright v) (x : X) :
    augmentation (leg (incoming 0) v (unit x)) 3 = (v 0 3) x := by
  rw [leg,KSModel.Tensor.evaluate _ 2 (ordered a)]
  rfl

theorem seesInput (a : Bright v) :
    sees (group (KSSlot.single X)) (one X 0).D (plain Y).D (leg (outgoing 0) v) := by
  obtain ⟨x,u⟩ := DFunLike.ne_iff.mp a.alive
  have t : ![x,0,0,0] ∈ KSSlot.single X (-1) := by
    intro j h
    fin_cases j <;> norm_num [KSSlot.position] at h <;> rfl
  have b := (KSWeighted.unit (KSSlot.single X)).degree _ _ t
  rw [add_zero] at b
  refine ⟨-1,_,b,?_,?_⟩
  · rw [KSBar.Complex.sectionMap,oneZero,AddMonoidHom.zero_apply,map_zero]
  rintro ⟨y,e⟩
  have h := congrArg augmentation e
  rw [KSBar.Complex.commute,atInput a] at h
  exact u h.symm

theorem seesOutput (a : Bright v) :
    sees (group (KSSlot.base X)) (plain X).D (one Y 0).D (leg (incoming 0) v) := by
  obtain ⟨x,u⟩ := DFunLike.ne_iff.mp a.alive
  have t : x ∈ KSSlot.base X 0 := fun h => (h rfl).elim
  have b := (KSWeighted.unit (KSSlot.base X)).degree _ _ t
  rw [add_zero] at b
  refine ⟨0,_,b,?_,?_⟩
  · rw [KSBar.Complex.sectionMap]
    exact map_zero _
  rintro ⟨y,e⟩
  have h := congrArg (fun b : KSBar.Group (Box Y) => augmentation b 3) e
  change augmentation ((one Y 0).D y) 3 = augmentation (leg (incoming 0) v (unit x)) 3 at h
  rw [KSBar.Complex.commute,oneZero,AddMonoidHom.zero_apply,atOutput a] at h
  exact u h.symm

end
end KSLeading