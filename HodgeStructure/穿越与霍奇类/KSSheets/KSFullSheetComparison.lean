import KSFullSheetFrames

namespace KSSheet
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ Lift shift shiftZero shiftPlus sector reset)
open KSDeck (Γ V Sec)
open KSSeed (Period displacement)
open KSSingle (coords project mark)

variable {A : Type} [AddCommGroup A] [Module ℂ A]
    {U : KSDeck.System A} (T : Lift U)

open KSSingle (transfer move feed action system Lifted)
open KSArrow (slotAt)
open KSUnary (Word Arrow pair)
variable [FiniteDimensional ℂ A]
variable {W : KSDeck.System A} (P : Lift W)
variable (s t : Fin 6) (b c : Bool)
    (h : slotAt s b = slotAt t c) (r : matchAll T s t P)

/-- Recentring a one-pair coefficient by the projected normal
translation is conjugate to using the physical sheet. -/
theorem restore (a : Δ) (z : V) (u : Sec A) :
    T.U a z (((action c T).move a u).val z) =
      (lift T c (mark c a) u).val (shift a z) := by
  rw [value,sectorClear,KSSingle.atInput]
  have e (v : A) : T.U a z v =
      T.U (axis c (mark c a)) (shift (project c a) z) (T.U (project c a) z v) := by
    rw [←T.comp,split]
  rw [e,LinearEquiv.apply_symm_apply]

include h r in
theorem frame (u : Sec A) (m : Γ) (z : V) :
    P.U (m,0) z ((normalize T s t c u m).val z) =
      (lift T c (mark b (m,0)) u).val (move s t (sector m z)) := by
  change P.U (m,0) z (((action c T).move (transfer s t (m,0)) u).val (move s t z)) =
    (lift T c _ _).val (move s t (shift (m,0) z))
  rw [←r,restore,KSSingle.transferAction,markTransfer s t b c h]

def transport : KSSingle.Pull (system c T) (pair W.data b) :=
  pull T s t b c h (toTangent T s t P r)

theorem literal (x : Arrow (system c T)) (i : Fin 4) (w : Word) (m : Γ) (z : V) :
    P.U (m,0) z ((((transport T P s t b c h r).apply x).letter i w m).val z) =
      (raw T c x i (transfer s t ∘ w) (mark b (m,0))).val (move s t (sector m z)) := by
  rw [pulling]
  exact frame T P s t b c h r _ _ _

end
end KSSheet