import KSFullPlaneLift

namespace KSPlane
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (Γ V I Sec Data plane downstairs reg)
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable [FiniteDimensional ℂ A]
namespace Lift
variable {T : KSDeck.System A} (M : Lift T)

omit [FiniteDimensional ℂ A] in
theorem relate (m : Γ) (a : Δ) (z : V) (x : A) :
    M.U a (sector m z) (M.U (m,0) z x) =
      M.U (m+a.1,0) (KSDeck.shift a.2 z) (T.U a.2 z x) := by
  have h : (m,(0:Γ)) + a = (0,a.2) + (m+a.1,0) :=
    Prod.ext (zero_add _).symm ((zero_add _).trans (add_zero _).symm)
  rw [sector,←M.comp,h,M.comp,tangential,M.tangent]

def place (m : Γ) : Sec A →+ Sec A where
  toFun s := ⟨fun z => M.U (m,0) (reset m z) (s.val (reset m z)),
    KSDeck.pre (KSDeck.variableApply (fun z => (M.U (m,0) z).toLinearMap)
      (M.varies (m,0)) (KSDeck.analytic s)) (shiftAnalytic (-m,0))⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

def returning (m : Γ) : Sec A →+ Sec A where
  toFun s := ⟨fun z => (M.U (m,0) z).symm (s.val (sector m z)),
    KSDeck.variableApply (fun z => (M.U (m,0) z).symm.toLinearMap)
      (M.inverseVaries (m,0)) (KSDeck.pre (KSDeck.analytic s) (shiftAnalytic (m,0)))⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

theorem placed (m : Γ) (s : Sec A) (z : V) :
    (M.place m s).val (sector m z) = M.U (m,0) z (s.val z) := by
  change M.U (m,0) (reset m (sector m z)) (s.val (reset m (sector m z))) = _
  rw [resetSector]

theorem recovered (m : Γ) (s : Sec A) (z : V) :
    (M.returning m s).val z = (M.U (m,0) z).symm (s.val (sector m z)) := rfl

theorem round (m : Γ) (s : Sec A) : M.returning m (M.place m s) = s := by
  apply Subtype.ext
  funext z
  rw [M.recovered,M.placed,LinearEquiv.symm_apply_apply]

theorem back (m : Γ) (s : Sec A) : M.place m (M.returning m s) = s := by
  apply Subtype.ext
  funext z
  obtain ⟨w,rfl⟩ := (Function.RightInverse.surjective (sectorReset m)) z
  rw [M.placed,M.recovered,LinearEquiv.apply_symm_apply]

theorem actualFrame (a : Δ) (m : Γ) (z : V) (s : Sec A) :
    M.U a z ((M.place m (T.data.move a.2 s)).val z) =
      (M.place (m+a.1) s).val (shift a z) := by
  obtain ⟨w,rfl⟩ := (Function.RightInverse.surjective (sectorReset m)) z
  rw [M.placed,M.relate,transport,M.placed,KSDeck.Data.moveValue]
  exact congrArg _ (LinearEquiv.apply_symm_apply _ _)

end Lift

end
end KSPlane