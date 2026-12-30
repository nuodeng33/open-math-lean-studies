import KSFullSheetSimple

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

open KSUnary (Word Arrow horizontal delta)
open KSSingle (system action)
variable [FiniteDimensional ℂ A] (b : Bool)

def lift (m : Period) : Sec A →+ Sec A where
  toFun u := ⟨fun z => T.U (axis b m) (clear b m z) (u.val (clear b m z)),
    KSDeck.pre (KSDeck.variableApply (fun z => (T.U (axis b m) z).toLinearMap)
      (T.varies (axis b m)) (KSDeck.analytic u)) (KSPlane.shiftAnalytic _)⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

theorem value (m : Period) (u : Sec A) (z : V) :
    (lift T b m u).val z = T.U (axis b m) (clear b m z) (u.val (clear b m z)) := rfl

theorem conjugation (m : Period) (a : Δ) (u : Sec A) (z : V) :
    T.U a z ((lift T b m ((action b T).move a u)).val z) =
    (lift T b (m + mark b a) u).val (shift a z) := by
  let x := clear b m z
  let y := (action b T).move a u
  have h : T.U a z (T.U (axis b m) x (y.val x)) =
      T.U (axis b m + a) x (y.val x) := by
    rw [T.comp,resetClear]
  rw [value,value,h,retains,T.comp,clearAdd]
  unfold y x
  rw [KSSingle.atInput,LinearEquiv.apply_symm_apply]

/-- All homogeneous cochain components on every translated sheet, in
the original frame at z, are defined from a single lifted arrow. -/
def raw (x : Arrow (system b T)) (i : Fin 4) (s : Word) (m : Period) : Sec A :=
  lift T b m (x.letter i s)

theorem descends (x : Arrow (system b T)) (i : Fin 4) (s : Word)
    (m : Period) (a : Δ) (z : V) :
    T.U a z ((raw T b x i (KSUnary.addAll a s) m).val z) =
      (raw T b x i s (m + mark b a)).val (shift a z) := by
  rw [raw,x.equivariance]
  exact conjugation _ _ _ _ _ _

end
end KSSheet