import KSFullEquivReceive

namespace KSEquiv
open KSTranslate KSLane
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSPlane (Lift Δ shift reset sector)
open KSBlock (label depends index)
open KSKoszul (Box)
open KSUnary (Word)
open KSSeed (Period)
variable {X Y : Type}
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    {U : KSDeck.System X} {W : KSDeck.System Y}
    (b : Bool) (T : Lift U) (S : Lift W)

open KSPlane (grid)
open KSRidge (pre post pairHom)

theorem head (h : KSFactors.launch T) (H : (grid X).Total) :
    intertwines source (middle T) (fun z => pre T z H) := by
  apply out normals vertical (middle T)
    (fun z m => (KSSplice.firstMap (reset m z) X).realizes 4 (KSBlock.data z T H m))
  intro a z m x
  have d := h (reset m z) a m 4 H x
  rw [KSPlane.sectorReset,←resets] at d
  exact d

theorem tail (h : KSFactors.arrive T) (H : (grid (X →ₗ[ℂ] ℂ)).Total) :
    intertwines (middle T) target (fun z => post (KSPush.dual T) z H) := by
  apply into normals (middle T) vertical
    (fun z m => (KSSplice.lastMap (reset m z) X).realizes 4
      (KSBlock.data z (KSPush.dual T) H m))
  intro a z m x
  have d := h (reset m z) a m 4 H x
  rw [KSPlane.sectorReset,←resets] at d
  exact d

theorem joint (a : Δ) (i j : Period) :
    KSBlock.joint b (i+normal b a) (j+normal (!b) a)=KSBlock.joint b i j + a.1 := by
  cases b <;> rfl

theorem cross (h : KSFactors.pass b T S) (H : (grid (X →ₗ[ℂ] Y)).Total) :
    intertwines (incoming b T) (outgoing (!b) S) (fun z => pairHom b (T.hom S) z H) := by
  apply matrix (normal b) (normal (!b)) (bars (box T)) (bars (box S))
    (fun z i j =>
      let m := KSBlock.joint b i j
      (KSSplice.cross (X:=X) (Y:=Y) (reset m z) b).realizes 4 (KSBlock.data z (T.hom S) H m))
  intro a z i j x
  let m := KSBlock.joint b i j
  have d := h (reset m z) a m 4 H x
  rw [KSPlane.sectorReset,←resets] at d
  dsimp only
  rw [joint]
  exact d

end
end KSEquiv