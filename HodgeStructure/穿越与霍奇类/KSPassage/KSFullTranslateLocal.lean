import KSFullTranslateResidual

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

def fibre : Transport M := fun a z => (T.U a z).toLinearMap.toAddMonoidHom
def box : Transport (Box M) := fun a z => atBox (T.U a z)

theorem fibreLaw : Action (fibre T) :=
  ⟨T.unit,T.comp⟩

theorem boxLaw : Action (box T) :=
  ⟨fun y x => funext fun j => T.unit y (x j),
    fun a b y x => funext fun j => T.comp a b y (x j)⟩

theorem fibreDegree : Hom (KSSlot.base M) (KSSlot.base M) 0 (fibre T a z) := by
  refine ⟨map_smul (T.U a z),?_⟩
  intro i x h e
  rw [h (by omega),map_zero]

theorem boxDegree : Hom (KSSlot.single M) (KSSlot.single M) 0 (box T a z) := by
  refine ⟨map_smul (KSHomotopy.once (T.U a z).toLinearMap),?_⟩
  intro i x h u e
  change T.U a z (x u)=0
  rw [h u (by omega),map_zero]

variable [FiniteDimensional ℂ M]

theorem whole : Acts (KSSlot.base M) (fibre T) :=
  ⟨fibreLaw T,fun a => test (fun z => (fibreDegree a z T).scales)
    (fun p x => ofReg (T.varies a x) p),fun a z => fibreDegree a z T⟩

theorem singles : Acts (KSSlot.single M) (box T) :=
  ⟨boxLaw T,fun a => test (fun z => (boxDegree a z T).scales)
    (fun p x => tuple fun i => ofReg (T.varies a (x i)) p),fun a z => boxDegree a z T⟩

end
end KSTranslate