import KSFullEquivProducts

namespace KSTransition
open KSTranslate
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSPlane (Lift Δ)
open KSSingle (transfer move)
open KSSeed (Period)
open KSRecode (switch summed expanded)
open KSSheet (matchAll)
open KSArrow (slotAt)
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {U U' : KSDeck.System X} {W W' : KSDeck.System Y}
    (s t k : Fin 6) (i j b : Bool)

variable {T : Lift U} {T' : Lift U'}

theorem dual [FiniteDimensional ℂ X] (h : matchAll T' s t T) :
    matchAll (KSPush.dual T') s t (KSPush.dual T) := by
  intro a z
  change LinearEquiv.arrowCongr (T'.U (transfer s t a) (move s t z))
      (LinearEquiv.refl ℂ ℂ) = LinearEquiv.arrowCongr (T.U a z) (LinearEquiv.refl ℂ ℂ)
  rw [h]

theorem middleAt (h : matchAll T' s t T) (a : Δ) (z : V) (x : KSBar.Group X) :
    middle T' (transfer s t a) (move s t z) (switch s t x) =
      switch s t (middle T a z x) := by
  rw [middle,bars,fibre,h]
  exact (DFunLike.congr_fun (KSRecode.moves (transfer s t) (fibre T a z) a) x).symm

theorem central (h : matchAll T' s t T) :
    intertwines (middle T) (rebase s t (middle T')) (fun _ => switch s t) :=
  middleAt s t h

theorem singleAt (h : matchAll T' s t T) (a : Δ) (z : V) (x : KSBlock.singleBar X) :
    bars (box T') (transfer s t a) (move s t z) (switch s t x) =
      switch s t (bars (box T) a z x) := by
  rw [bars,box,h]
  exact (DFunLike.congr_fun (KSRecode.moves (transfer s t) (box T a z) a) x).symm

end
end KSTransition