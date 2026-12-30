import KSFullSpliceThree

namespace KSReadout
open KSUnary KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ Lift grid Cell tag reindex jump nerve)
open KSDeck (Γ V Sec)
open KSSingle (coords)
variable {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  {U : KSDeck.System A} (T : Lift U) (m : Γ) (z : V)

variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {B : KSBar.Complex M} {C : KSBar.Complex N}
open KSInflate (read model pair)

theorem cellBase : KSInflate.cell 0 0 = KSPlane.base := KSPlane.cellZero _

theorem current (X : (grid A).Total) (i j : Fin 4) :
    read T m z X 0 0 i j =
      T.U (m,0) z ((X 0 (m,KSPlane.base) i j).val z) := by
  rw [KSInflate.read,KSInflate.value]
  change T.U _ _ ((U.data.move 0 (X 0 (m+0,KSInflate.cell 0 0) i j)).val z) = _
  erw [add_zero,cellBase,KSDeck.Data.moveZero]

theorem surface {X : (grid A).Total} {F : V → A} (a : T.actual F X) (h : KSDeck.plane z) :
    read T m z X 0 0 = bottom (bottom (T.U (m,0) z (F z))) := by
  have c := ((T.actualIff _ _).mp a).2 m z h
  have r : ∀ i j, i≠3 ∨ j≠3 → read T m z X 0 0 i j = 0 := by
    intro i j u
    have k : 0 + (wt i + wt j) ≠ 4 := by
      fin_cases i <;> fin_cases j <;> first | decide | simp at u
    erw [current,a.1.1 _ _ _ _ k]
    exact map_zero _
  funext i j
  fin_cases i <;> fin_cases j <;> first | exact r _ _ (by decide) | exact (current T m z X 3 3).trans (congrArg (T.U (m,0) z) c)

theorem detects {X : (grid A).Total} {F : V → A} (a : T.actual F X)
    (h : KSDeck.plane z) (q : F z ≠ 0) (K : KSModel.Tensor B C (model A z))
    (d : B.d = 0) (e : C.d = 0) (u : ∀ x, K.read (bottom (bottom x))=0 → x=0) :
    ¬KSModel.null B C (pair T m z K X) := by
  refine K.detects 4 (KSInflate.focus T m z X) d e ?_
  rw [surface _ _ _ a h]
  intro r
  exact q ((T.U (m,0) z).injective ((u _ r).trans (map_zero _).symm))

end
end KSReadout