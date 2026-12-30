import KSFullTranslateLocal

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

variable {U : KSDeck.System M} (T : Lift U)

theorem commutes (f : ℂ × ℂ) :
    KSAction.compatible (box T a z) (KSShift.one M f) (KSShift.one M f) := by
  refine ⟨?_,KSHomotopy.onceD _ _⟩
  intro x
  change KSKoszul.act (T.U a z).toLinearMap (-KSKoszul.parity x) =
    -KSKoszul.parity (KSKoszul.act (T.U a z).toLinearMap x)
  funext i
  fin_cases i <;> simp [KSKoszul.act,KSKoszul.parity]

theorem rowLabels :
    labels (normal b) (bars (box T)) (fun z i => oneD z b M i) := by
  intro a z i x
  change slide a _ (oneD z b M i x) = oneD (shift a z) b M (i+normal b a) (slide a _ x)
  rw [oneD,oneD,hold]
  exact KSAction.chain _ _ _ _ (commutes a z T _) x

def source : Transport KSRidge.R := direct normals vertical
def target : Transport KSRidge.R' := cartesian normals vertical

def incoming : Transport (KSRidge.B M) := direct (normal b) (bars (box T))
def outgoing : Transport (KSRidge.C M) := cartesian (normal b) (bars (box T))
def middle : Transport (KSRidge.P M) := bars (fibre T)

open KSChannel (beginAt endAt input output mid)
variable [FiniteDimensional ℂ M]

theorem sourceValid :
    Valid (simple KSRidge.R) beginAt KSRidge.r source :=
  directValid normals vertical _ doubleD verticalAction verticalLabels

theorem targetValid :
    Valid (each Γ stage) endAt (fun z => KSLane.product (doubleD z)) target :=
  cartesianValid normals vertical _ doubleD verticalAction verticalLabels

theorem incomingValid :
    Valid (simple (KSRidge.B M)) (input M) (KSRidge.left M b) (incoming b T) :=
  directValid (normal b) (bars (box T)) _ (fun z i => oneD z b M i)
    (bar _ _ (singles T)) (rowLabels b T)

theorem outgoingValid :
    Valid (each Period (singleBar M)) (output M) (fun z => KSLane.product (oneD z b M))
      (outgoing b T) :=
  cartesianValid (normal b) (bars (box T)) _ (fun z i => oneD z b M i)
    (bar _ _ (singles T)) (rowLabels b T)

theorem middleValid :
    Valid (simple (KSRidge.P M)) (mid M) (fun _ => defaultD M) (middle T) := by
  have h := bar _ _ (whole T)
  exact ⟨h.data,h.hol,h.grade,fun a z x =>
    KSAction.chain _ _ _ _ (KSFrame.onPlain (T.U a z)) x⟩

end
end KSTranslate