import KSFullInflateDifferential

namespace KSInflate
open KSUnary KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ Lift grid Cell tag reindex jump nerve)
open KSDeck (Γ V Sec)
open KSSingle (coords)
variable {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  {U : KSDeck.System A} (T : Lift U) (m : Γ) (z : V)

theorem addCell (p : ℕ) (a : Δ) (s : Word) : cell p (addAll a s) = cell p s := by
  apply Subtype.ext
  funext i
  exact add_sub_add_right_eq_sub _ _ _

theorem mark (p : ℕ) (a : Δ) (s : Word) :
    place m p (addAll a s) = place (m+a.1) p s := by
  rw [place,place,addCell]
  apply congrArg (fun t : Γ => (t,cell p s))
  change m + ((s 0).1 + a.1) = m + a.1 + (s 0).1
  abel

theorem action (r : Γ) (q : Γ) (x : Sec A) :
    U.U r z ((U.data.move (q+r) x).val z) =
      (U.data.move q x).val (KSDeck.shift r z) := by
  rw [add_comm,←KSDeck.Data.successive]
  exact LinearEquiv.apply_symm_apply _ _

theorem equivariance (H : (grid A).Total) (p : ℕ) (a : Δ) (s : Word) (i j : Fin 4) :
    T.U a (KSPlane.sector m z) (read T m z H p (addAll a s) i j) =
      read T (m+a.1) (KSDeck.shift a.2 z) H p s i j := by
  erw [read,read,value,value,T.relate,mark]
  change T.U (m+a.1,0) (KSDeck.shift a.2 z)
    (U.U a.2 z ((U.data.move ((s 0).2+a.2) _).val z)) = _
  erw [action]

theorem regular (H : (grid A).Total) (p : ℕ) (s : Word) (i j : Fin 4) :
    KSDeck.reg (fun y => read T m y H p s i j) := by
  apply KSDeck.variableApply (fun y => (T.U (m,0) y).toLinearMap) (T.varies (m,0))
  exact KSDeck.analytic (U.data.move (s 0).2 (H p (place m p s) i j))

end
end KSInflate