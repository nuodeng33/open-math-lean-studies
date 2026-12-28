import TurnBatch

open Finset
open scoped Classical
noncomputable section
namespace SpectralMenu

open PowerSeries Block

variable {r m g n b N j : ℕ}

open StructureCompetition SupportChoice

/-- The carrier is defined by simultaneous determinant and divisibility
tests. Closure under addition and scaling follows from batch_iff. -/
def simultaneous (e b N : ℕ) (hm : 1 ≤ m) (x : Profile r) :
    Submodule ℂ (Fin N → ℂ) where
  carrier := {a | Batch m e b x a}
  zero_mem' := (batch_iff (e := e) (b := b) hm x _).mpr (Submodule.zero_mem _)
  add_mem' := fun ha hb => (batch_iff hm x _).mpr
    (Submodule.add_mem _ ((batch_iff hm x _).mp ha) ((batch_iff hm x _).mp hb))
  smul_mem' := fun c _ ha => (batch_iff hm x _).mpr
    (Submodule.smul_mem _ c ((batch_iff hm x _).mp ha))

theorem simultaneous_eq (e b N : ℕ) (hm : 1 ≤ m) :
    simultaneous (r := r) e b N hm = axes (within (r := r) m e b N) := by
  funext x
  ext a
  exact batch_iff hm x a

/-- Exact errors and the two universal lower bounds on the actual
simultaneous input space. -/
def Score (U : Profile r → Submodule ℂ (Fin N → ℂ)) (j : ℕ) (c : ℝ) : Prop :=
  W (rows U) (marks N) j = c ∧
  W_R (out U) (marks N) j = c ∧ W_M (out U) (marks N) j = c ∧
  (Nonempty (ConnectedComponents (robustLocus (out U)))) ∧
  (Nonempty (ConnectedComponents (stableCore (out U)))) ∧
  ∀ (D : Type) [TopologicalSpace D] (f : D → Pts U),
    Continuous f → Function.Surjective f →
    (Nonempty (ConnectedComponents (robustLocus (out U ∘ f))) →
       c ≤ W_R (out U ∘ f) (marks N) j) ∧
    (Nonempty (ConnectedComponents (stableCore (out U ∘ f))) →
       c ≤ W_M (out U ∘ f) (marks N) j)

theorem batch_score {e : ℕ} (hr : 2 ≤ r) (hm : r ≤ m) (hb : r ≤ b+1)
    (he : e < r-1) (hN : 0 < N) (hj : 0 < j) :
    Score (simultaneous (r := r) (m := m) e b N (by omega)) j
      (if N ≤ j*(e+1) then 0 else 1) := by
  rw [simultaneous_eq]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := intrinsic_price hr hm hb he hN hj
  obtain ⟨u,v⟩ := axes_components (within (r := r) m e b N)
  exact ⟨h₁,h₂,h₃,u,v,h₄⟩

theorem batch_gap {e : ℕ} (hr : 2 ≤ r) (hm : r ≤ m) (hb : r ≤ b+1)
    (he : e < r-1) (hN : e+1 < N) :
    Gamma (rows (simultaneous (r := r) (m := m) e b N (by omega))) (marks N) = 1 := by
  rw [simultaneous_eq]
  exact price_gap hr hm hb he hN

end SpectralMenu
end
