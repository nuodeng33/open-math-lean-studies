import KSFullSheetRaw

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

open KSUnary (Word Arrow horizontal delta equations)
open KSSingle (system)
open KSKoszul (D Box parity)
variable [FiniteDimensional ℂ A] (b : Bool)

theorem high (m : Period) (s : Word) (x : Arrow (system b T))
    (h : s 0 = 0) :
    raw T b x 3 s m = lift T b m x.a := by
  change lift T b m ((system b T).toAction.move (s 0) x.a) = _
  rw [h,KSUnary.Action.identity]

theorem face (x : Arrow (system b T)) (i : Fin 4) (s : Word) (m : Period) :
    delta (horizontal i) (fun t => raw T b x i t m) s =
      lift T b m (x.deletion s i) := by
  rw [←x.boundary]
  simp only [raw,delta,map_sum,map_zsmul]

def column (x : Arrow (system b T)) (s : Word) (m : Period) (z : V) : Box A :=
  fun i => (raw T b x i s m).val z

def changeTerm (x : Arrow (system b T)) (s : Word) (m : Period) (z : V) : Box A :=
  fun i => (delta (horizontal i) (fun t => raw T b x i t m) s).val z

theorem valid (x : Arrow (system b T)) (s : Word) (m : Period) (z : V) :
    D (coords b z - displacement m) (column T b x s m z) =
      parity (changeTerm T b x s m z) := by
  rw [←actualCoords]
  funext i
  let y := clear b m z
  let p := T.U (axis b m) y
  fin_cases i
  · change 0 = (delta (horizontal 0) (fun t => raw T b x 0 t m) s).val z
    rw [face]
    exact (map_zero p).symm
  · change y (KSUnary.second b) • (raw T b x 0 s m).val z =
      -(delta (horizontal 1) (fun t => raw T b x 1 t m) s).val z
    rw [face]
    change _ = -p (-(y (KSUnary.second b) • (x.letter 0 s).val y))
    rw [map_neg,neg_neg,map_smul]
    rfl
  · change -(y (KSUnary.first b) • (raw T b x 0 s m).val z) =
      -(delta (horizontal 2) (fun t => raw T b x 2 t m) s).val z
    rw [face]
    change _ = -p (y (KSUnary.first b) • (x.letter 0 s).val y)
    rw [map_smul]
    rfl
  change -(y (KSUnary.first b) • (raw T b x 1 s m).val z) -
    y (KSUnary.second b) • (raw T b x 2 s m).val z =
      (delta (horizontal 3) (fun t => raw T b x 3 t m) s).val z
  rw [face]
  change -(y (KSUnary.first b) • p ((x.letter 1 s).val y)) -
    y (KSUnary.second b) • p ((x.letter 2 s).val y) =
      p (-(y (KSUnary.first b) • (x.letter 1 s).val y +
        y (KSUnary.second b) • (x.letter 2 s).val y))
  rw [map_neg,map_add,map_smul,map_smul]
  abel

end
end KSSheet