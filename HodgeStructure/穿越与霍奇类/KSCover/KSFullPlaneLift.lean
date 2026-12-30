import KSFullPlaneEquality

namespace KSPlane
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (Γ V I Sec Data plane downstairs reg)
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable {B : Type} [AddCommGroup B] [Module ℂ B]

structure Lift {A : Type} [AddCommGroup A] [Module ℂ A] (T : KSDeck.System A) where
  U : Δ → V → A ≃ₗ[ℂ] A
  varies : ∀ a m, reg (fun z => U a z m)
  comp : ∀ a b z m, U (a+b) z m = U b (shift a z) (U a z m)
  tangent : ∀ a z, U (0,a) z = T.U a z

namespace Lift
variable {T : KSDeck.System A} {P : KSDeck.System B}
  (M : Lift T) (N : Lift P)

theorem unit (z : V) (x : A) : M.U 0 z x = x := by
  change M.U (0,0) z x = _
  rw [M.tangent,T.unit]

theorem inverse (a : Δ) (z : V) (x : A) :
    (M.U a z).symm x = M.U (-a) (shift a z) x := by
  obtain ⟨u,rfl⟩ := (M.U a z).surjective x
  rw [LinearEquiv.symm_apply_apply,←M.comp,add_neg_cancel,M.unit]

theorem inverseVaries (a : Δ) (x : A) :
    reg (fun z => (M.U a z).symm x) := by
  simp_rw [M.inverse]
  exact KSDeck.pre (M.varies (-a) x) (shiftAnalytic a)

theorem inverseComp (a b : Δ) (z : V) (x : A) :
    (M.U a z).symm ((M.U b (shift a z)).symm x) = (M.U (a+b) z).symm x := by
  apply (M.U (a+b) z).injective
  rw [LinearEquiv.apply_symm_apply,M.comp,LinearEquiv.apply_symm_apply,
     LinearEquiv.apply_symm_apply]

def conjugate (e : B ≃ₗ[ℂ] A) : Lift (T.conjugate e) where
  U a z := e.trans ((M.U a z).trans e.symm)
  varies a m := KSDeck.post (M.varies a (e m)) e.symm.toLinearMap
  comp := by intro a b z m;simp only [LinearEquiv.trans_apply,M.comp,LinearEquiv.apply_symm_apply]
  tangent := by intro a z;rw [M.tangent];rfl

def constant : Lift KSDeck.System.constant where
  U _ _ := LinearEquiv.refl ℂ ℂ
  varies _ m := KSDeck.const m
  comp _ _ _ _ := rfl
  tangent _ _ := rfl

variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]

def hom : Lift (T.hom P) where
  U a z := LinearEquiv.arrowCongr (M.U a z) (N.U a z)
  varies := by
    intro a F
    apply KSDeck.operator
    intro x
    exact KSDeck.variableApply (fun z => (N.U a z).toLinearMap) (N.varies a)
      (KSDeck.post (M.inverseVaries a x) F)
  comp := by
    intro a b z F
    apply LinearMap.ext
    intro x
    rw [LinearEquiv.arrowCongr_apply,LinearEquiv.arrowCongr_apply,
      LinearEquiv.arrowCongr_apply,N.comp,M.inverseComp]
  tangent := by intro a z;rw [M.tangent,N.tangent];rfl

end Lift

end
end KSPlane