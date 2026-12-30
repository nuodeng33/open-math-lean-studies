import KSFullSingleAll

namespace KSReceipt
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (Γ V)
open KSPlane (Lift)
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable [FiniteDimensional ℂ A] {U : KSDeck.System A} (M : Lift U)

def evaluate (z : V) (D : A ≃ₗ[ℂ] A) (a b : A)
    (x y : (KSPlane.grid A).Total) :=
  (KSPlane.nerve U.data).cech.Cycle x ∧ (KSPlane.nerve U.data).cech.Cycle y ∧
  (KSPlane.nerve U.data).cech.EqualNonzero x y ∧
  (∀ m, D (M.center m z x)=a ∧ D (M.center m z y)=b) ∧ a=b ∧ a≠0

theorem centers (z : V) (h : KSDeck.plane z) (D : A ≃ₗ[ℂ] A) {a b : A}
    {x y : (KSPlane.grid A).Total} {F H : V → A}
    (e : D (F z) = a) (t : D (H z) = b)
    (q : F z = H z) (u : F z ≠ 0)
    (f : M.actual F x) (g : M.actual H y)
    (p : (KSPlane.nerve U.data).cech.EqualNonzero x y) :
    evaluate M z D a b x y := by
  obtain ⟨x₀,x₁⟩ := (M.actualIff _ _).mp f
  obtain ⟨y₀,y₁⟩ := (M.actualIff _ _).mp g
  refine ⟨x₀,y₀,p,fun m => ?_,?_,?_⟩
  · rw [M.eval,M.eval,x₁ _ z h,y₁ _ z h,e,t]
    exact ⟨rfl,rfl⟩
  · rw [←e,←t,q]
  exact fun v => u (D.injective (e.trans (v.trans (map_zero _).symm)))

end
end KSReceipt