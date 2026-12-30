import KSFullPlaneEight

namespace KSPlane
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSKoszul
open KSDeck (Γ V I Sec Data plane downstairs reg)
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable [FiniteDimensional ℂ A]
namespace Lift
variable {T : KSDeck.System A} (M : Lift T)

def center (m : Γ) (z : V) (x : (grid A).Total) :=
  (M.U (m,0) z).symm ((M.place m (x 0 (m,base) 3 3)).val (sector m z))

theorem eval (m : Γ) (z : V) (x : (grid A).Total) :
    M.center m z x = (x 0 (m,base) 3 3 : Sec A).val z := by
  erw [center,M.placed,LinearEquiv.symm_apply_apply]

def agreement (z : V) (D : A ≃ₗ[ℂ] A) (a b : A) :=
  M.geometry ∧ ∃ x y, (nerve T.data).cech.Cycle x ∧ (nerve T.data).cech.Cycle y ∧
    (nerve T.data).cech.EqualNonzero x y ∧
    (∀ m, D (M.center m z x) = a ∧ D (M.center m z y) = b) ∧ a=b ∧ a≠0

theorem upgrade {z : V} {D : A ≃ₗ[ℂ] A} {a b : A}
    (p : KSReframe.agreement T.data z D a b) : M.agreement z D a b := by
  obtain ⟨x,y,c,d,e,u,v,h,n⟩ := p
  refine ⟨⟨M.equation,M.coface,M.round,M.back⟩,up x,up y,upCycle _ c,upCycle _ d,
     upNonzero _ e,?_,h,n⟩
  intro m
  rw [M.eval,M.eval]
  exact ⟨u,v⟩

end Lift

end
end KSPlane