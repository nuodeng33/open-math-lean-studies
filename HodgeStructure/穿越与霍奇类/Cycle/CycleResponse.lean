import CyclePeriod
import TurnBatch

open Finset
open scoped Classical
noncomputable section
namespace SpectralMenu

namespace Renewal

open PowerSeries Block

variable {r m n d b N j : ℕ}

open StructureCompetition SupportChoice

variable {A : Type} (F : A → Modes r) {e : ℕ}

/-- The same choice of all r roots is used throughout a batch.
The competitor may choose a different spectrum, weights and clearing
price. Amplitudes are multiplied into the unnormalized trace. -/
def requests (m e b : ℕ) (x : A × Profile r) (a : Fin N → ℂ) : Prop :=
  ∃ y : Fin r → Series,
    (∀ i, constantCoeff (y i) = U ∧
      eqn m ((F x.1).a i) (x.2.val i) (y i) = 0) ∧
    ∀ i : Fin N, ∀ z : A × Profile r, ∀ c, Pay (F z.1) m z.2 (b+i.val) c →
      ∀ k ≤ m+r+(b+i.val), U^k ∣ U^(c+e)*coeff k (lift (a i) * (∑ l, y l))

theorem requests_iff (hm : 2 ≤ m) (x : A × Profile r) (a : Fin N → ℂ) :
    requests F m e b x a ↔ a ∈ axes (slack F m e b N) x := by
  constructor
  · rintro ⟨y,hy,h⟩ i hi
    by_contra hn
    apply hi
    intro z c hz
    exact ⟨y,hy,fun k hk => (scale_cancel hn _ _ _).mp (h i z c hz k hk)⟩
  intro h
  refine ⟨fun i => root m ((F x.1).a i) (x.2.val i),
    fun i => ⟨centered _ _ _,root_eq _ _ _ (by omega)⟩,?_⟩
  intro i z c hz k hk
  by_cases ha : a i = 0
  · simp [ha,lift,const]
  have hi : slack F m e b N x i := by_contra fun hw => ha (h i hw)
  exact (scale_cancel ha _ _ _).mpr ((realized _ hm _ _ _).mp (hi z c hz) k hk)

def response (e b N : ℕ) (hm : 2 ≤ m) (x : A × Profile r) :
    Submodule ℂ (Fin N → ℂ) where
  carrier := {a | requests F m e b x a}
  zero_mem' := (requests_iff (e := e) (b := b) F hm x _).mpr (Submodule.zero_mem _)
  add_mem' := fun ha hb => (requests_iff F hm x _).mpr
    (Submodule.add_mem _ ((requests_iff F hm x _).mp ha) ((requests_iff F hm x _).mp hb))
  smul_mem' := fun c _ ha => (requests_iff F hm x _).mpr
    (Submodule.smul_mem _ c ((requests_iff F hm x _).mp ha))

theorem response_eq (e b N : ℕ) (hm : 2 ≤ m) :
    response F e b N hm = axes (slack F m e b N) := by
  funext x
  ext a
  exact requests_iff F hm x a

/-- Exact errors and the two universal lower bounds on the actual
simultaneous input space. -/
def BatchScore [TopologicalSpace A] (U : A × Profile r → Submodule ℂ (Fin N → ℂ)) (j : ℕ) (c : ℝ) : Prop :=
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

/-- Both the complex spectrum and the complex weights are continuous
parameters. There is no common fixed frequency list across strategies. -/
theorem universal (hr : 2 ≤ r) (hm : r ≤ m) (b N e j : ℕ)
    (hN : 0 < N) (hj : 0 < j) :
    BatchScore (response (@spectrum r) (m := m) e b N (by omega)) j
      (if min N r ≤ j*(e+1) then 0 else 1) := by
  rw [response_eq]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := all_scores hr hm b N e j hN hj
  obtain ⟨u,v⟩ := axes_components (slack (@spectrum r) m e b N)
  exact ⟨h₁,h₂,h₃,u,v,h₄⟩

theorem continuum_cover (hr : 2 ≤ r) (hm : r ≤ m) (b N e j : ℕ) (hj : 0 < j) :
    Covers (slack (@spectrum r) m e b N) j ↔ min N r ≤ j*(e+1) := by
  obtain ⟨a,ha⟩ := circle hr le_rfl
  exact periodic_cover spectrum hr hm a ((ha r).mpr dvd_rfl) b N j e hj

end Renewal
end SpectralMenu
end
