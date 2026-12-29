module

public import RankCompetition.TR05.JetContact

/-!
Ordinary independence transfers to every indexing by clusters.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

variable {I X D V : Type} [Fintype I] {b : I → ℕ}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem reindex {r : ℕ} (hr : ∑ i, b i = r) (A : X → D →ₗ[ℝ] V) (x : Fin r → X)
    (h : ∀ v : Fin r → D, ∑ k, A (x k) (v k) = 0 → v = 0) :
    ∃ y : Table b X, Function.Injective (frame b A y) := by
  let e := Fintype.equivFinOfCardEq (α := Σ i, Fin (b i))
    (show Fintype.card (Σ i, Fin (b i)) = r by simp [hr])
  let y : Table b X := fun i j => x (e ⟨i,j⟩)
  refine ⟨y,LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)⟩
  intro u hu
  let w : Fin r → D := fun k => u (e.symm k).1 (e.symm k).2
  have ew (i : I) (j : Fin (b i)) : w (e ⟨i,j⟩) = u i j :=
    congrArg (fun z : Σ i, Fin (b i) => u z.1 z.2) (e.symm_apply_apply ⟨i,j⟩)
  have hz : ∑ k, A (x k) (w k) = 0 := by
    rw [← Equiv.sum_comp e (fun k => A (x k) (w k)), Fintype.sum_sigma]
    simp only [ew]
    exact hu
  have hw := h w hz
  funext i j
  exact (ew i j).symm.trans (congrFun hw (e ⟨i,j⟩))

end RankCompetition.TR05.Jet
