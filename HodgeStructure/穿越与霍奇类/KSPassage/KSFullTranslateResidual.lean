import KSFullTranslateBars

namespace KSTranslate
open KSRegular
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSPlane (Δ shift)
open KSLevel (Weight Hom)
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {I : Type} [AddCommGroup I]

open KSSingle (move transfer mark coords)
open KSSeed (Period)
open KSPlane (Lift sector reset)
open KSBlock (stage singleBar label doubleD oneD defaultD)
open KSKoszul (Box Both)
open KSFrame (atBox)
open KSAction (slide)
variable (a : Δ) (z : V) (b : Bool)

def normal (b : Bool) : Δ →+ Period where
  toFun := mark b
  map_zero' := by cases b <;> rfl
  map_add' := KSSheet.combine b

def normals : Δ →+ Γ := AddMonoidHom.fst _ _

theorem hold (j : Period) :
    KSBlock.residual (shift a z) b (j+normal b a) = KSBlock.residual z b j := by
  rw [KSBlock.residual,KSBlock.residual,KSCob.shiftValue]
  change coords b z + KSDeck.holonomy (mark b a) - KSDeck.holonomy (j+mark b a) =
    coords b z - KSDeck.holonomy j
  rw [map_add]
  abel

theorem resets (m : Γ) :
    reset (m+a.1) (shift a z) = KSDeck.shift a.2 (reset m z) := by
  have h := KSPlane.transport a m (reset m z)
  rw [KSPlane.sectorReset] at h
  rw [h,KSPlane.resetSector]

theorem track (m : Γ) :
    label b (m+normals a) = label b m + normal b a := by
  cases b <;> rfl

def vertical : Transport stage :=
  bars (fun _ _ => AddMonoidHom.id (Both ℂ))

theorem verticalAction : Acts (KSWeighted.group (KSSlot.paired ℂ)) vertical :=
  bar _ _ ⟨⟨fun _ _ => rfl,fun _ _ _ _ => rfl⟩,
    fun _ => fixed _ (fun _ _ => rfl),fun _ _ => KSLevel.identity _⟩

theorem verticalLabels : labels normals vertical doubleD := by
  intro a z m x
  change slide a (AddMonoidHom.id _) (doubleD z m x) =
    doubleD (shift a z) (m+a.1) (slide a (AddMonoidHom.id _) x)
  rw [doubleD,doubleD,resets]
  exact KSAction.chain _ _ _ _ (KSFrame.onTwo (reset m z) a) x

end
end KSTranslate