import KSFullLeadingTesting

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

open KSBlock (emits receives defaultD oneD)
open KSChannel (input mid)
open KSLane (out into total)
open KSHit (sees)
variable (v : Γ → Word → Box (X →ₗ[ℂ] Y)) (z : V) (i : Bool)

theorem emitter (j : Period) (h : j ∈ labels z i) (a : Bright (v (index i j))) :
    sees (input X) (KSRidge.left X i z) (defaultD Y) (out (emits z i v)) := by
  apply KSHit.incoming (G:=oneD z i X) (u:=emits z i v) j
  rw [oneD,emits,show residual z i j=0 from sub_eq_zero.mpr h]
  exact seesInput a

theorem receiver (j : Period) (h : j ∈ labels z i) (a : Bright (v (index i j))) :
    sees (mid X) (defaultD X) (KSLane.product (oneD z i Y)) (into (receives z i v)) := by
  apply KSHit.outgoing (G:=oneD z i Y) (u:=receives z i v) j
  rw [oneD,receives,show residual z i j=0 from sub_eq_zero.mpr h]
  exact seesOutput a

theorem corrected (s t : Fin 6) (j : Period) (h : j ∈ labels z i)
    (a : Bright (v (index i j))) :
    sees (mid X) (defaultD X) (KSLane.product (oneD z i Y))
      ((into (receives z i v)).comp (KSRecode.switch s t)) :=
  KSHit.changeChart (KSPorts.full s t X) (KSPorts.same _) (KSWeighted.recodes t s _)
    (receiver v z i j h a)

end
end KSLeading