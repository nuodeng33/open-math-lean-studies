import KSFullDeckReverse

namespace KSDeck
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable {B : Type} [AddCommGroup B] [Module ℂ B]

/-- Matrices carrying an input in the frame at z to the frame at z+a. -/
structure System (A : Type) [AddCommGroup A] [Module ℂ A] where
  U : Γ → V → A ≃ₗ[ℂ] A
  varies : ∀ a m, reg (fun z => U a z m)
  unit : ∀ z m, U 0 z m = m
  comp : ∀ a b z m, U (a+b) z m = U b (shift a z) (U a z m)

namespace System

variable (T : System A) (P : System B)

theorem inverse (a : Γ) (z : V) (m : A) :
    (T.U a z).symm m = T.U (-a) (shift a z) m := by
  obtain ⟨x,rfl⟩ := (T.U a z).surjective m
  rw [LinearEquiv.symm_apply_apply,←T.comp,add_neg_cancel,T.unit]

theorem regular (a : Γ) (m : A) : reg (fun z => (T.U a z).symm m) := by
  simp_rw [T.inverse]
  exact pre (T.varies (-a) m) (shiftAnalytic a)

theorem unitRev (z : V) (m : A) : (T.U 0 z).symm m = m := by
  rw [T.inverse,neg_zero,T.unit]

theorem compRev (a b : Γ) (z : V) (m : A) :
    (T.U a z).symm ((T.U b (shift a z)).symm m) = (T.U (a+b) z).symm m := by
  apply (T.U (a+b) z).injective
  rw [LinearEquiv.apply_symm_apply,T.comp,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

def data : Data A where
  frame a z := (T.U a z).symm.toLinearMap
  zero := T.unitRev
  regular := T.regular
  combine := T.compRev

theorem descends (F : V → A)
    (h : ∀ a z, plane z → T.U a z (F z) = F (shift a z)) (a : Γ) (z : V) (p : plane z) :
    T.data.frame a z (F (shift a z)) = F z := by
  rw [←h a z p]
  exact LinearEquiv.symm_apply_apply _ _

def constant : System ℂ where
  U _ _ := LinearEquiv.refl ℂ ℂ
  varies _ m := const m
  unit _ _ := rfl
  comp _ _ _ _ := rfl

variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]

def hom : System (A →ₗ[ℂ] B) where
  U a z := LinearEquiv.arrowCongr (T.U a z) (P.U a z)
  varies := by
    intro a F
    apply operator
    intro x
    exact variableApply (fun z => (P.U a z).toLinearMap) (P.varies a)
      (post (T.regular a x) F)
  unit := by
    intro z F
    apply LinearMap.ext
    intro x
    rw [LinearEquiv.arrowCongr_apply,T.unitRev,P.unit]
  comp := by
    intro a b z F
    apply LinearMap.ext
    intro x
    rw [LinearEquiv.arrowCongr_apply,LinearEquiv.arrowCongr_apply,
      LinearEquiv.arrowCongr_apply,P.comp,T.compRev]

end System

end
end KSDeck