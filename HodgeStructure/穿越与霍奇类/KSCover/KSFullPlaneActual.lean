import KSFullPlaneFibres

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

def actual (P : V → A) (x : (grid A).Total) :=
  (nerve T.data).cech.Cycle x ∧
  ∀ m : Γ, ∀ z : V, plane (reset m z) →
    (M.place m (x 0 (m,base) 3 3)).val z =
      M.U (m,0) (reset m z) (P (reset m z))

theorem actualIff (P : V → A) (x : (grid A).Total) :
    M.actual P x ↔ displays T.data P x := by
  constructor
  · rintro ⟨a,h⟩
    refine ⟨a,fun m z k => ?_⟩
    have p := h m (sector m z) (by rwa [resetSector])
    erw [M.placed,resetSector] at p
    exact (M.U (m,0) z).injective p
  rintro ⟨a,h⟩
  refine ⟨a,fun m z k => ?_⟩
  exact congrArg (M.U (m,0) (reset m z)) (h m (reset m z) k)

def outputs (P Q : V → A) :=
  (∃ x, M.actual P x) ∧ (∃ y, M.actual Q y) ∧
  ∀ x y, M.actual P x → M.actual Q y → (nerve T.data).cech.EqualNonzero x y

def geometry :=
  (∀ m u, product (F m) (G m) (M.chart m u) = M.chart m
    (product KSDeck.f KSDeck.g u)) ∧
  (∀ p i (u : (grid A).Row p) (w : Γ × Cell (p+1)) (j k : Fin 4) (z : V),
    M.U (tag w.2 i) z (((M.chart w.1 ((nerve T.data).r p i u w)) j k).val z) =
      ((M.chart (reindex w i).1 (u (reindex w i))) j k).val (shift (tag w.2 i) z)) ∧
  (∀ m s, M.returning m (M.place m s) = s) ∧
  (∀ m s, M.place m (M.returning m s) = s)

theorem descend {P Q : V → A} (u : KSDeck.exhibits T.data P Q) :
    M.geometry ∧ M.outputs P Q := by
  refine ⟨⟨M.equation,M.coface,M.round,M.back⟩,?_⟩
  simpa only [outputs,M.actualIff] using
    (show (∃ x, displays T.data P x) ∧ (∃ y, displays T.data Q y) ∧
      ∀ x y, displays T.data P x → displays T.data Q y → (nerve T.data).cech.EqualNonzero x y
       from compare _ u)

end Lift

end
end KSPlane