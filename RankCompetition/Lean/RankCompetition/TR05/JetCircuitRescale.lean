module

public import RankCompetition.TR05.JetCircuitLift

/-!
Extract constant, first-order and second-order columns from the same perturbation.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group
namespace Circuit
open Polynomial
variable {I A B : Type} {s d r : ℕ}

variable {V : Type} [AddCommGroup V] [Module ℝ V]
    {M : ℝ → Submodule ℝ V} {u v w : V}

theorem steady (k : ℕ) (hk : k ≠ 0)
    (h : ∀ t : ℝ, u + t^k • v ∈ M t) : u ∈ special M := by
  have he : IsPoly (fun x : ℝ => x) := IsPoly.linear LinearMap.id
  exact ⟨_,(PMap.const u).add (PMap.smul (he.pow k) (PMap.const v)),
    by simp [zero_pow hk],fun t _ => h t⟩

theorem change_two (h : ∀ t : ℝ, u + t^2 • v ∈ M t)
    (h' : ∀ t : ℝ, u + t^2 • w ∈ M t) : v-w ∈ special M := by
  apply constant_in
  intro t ht
  have hx := (M t).sub_mem (h t) (h' t)
  rw [add_sub_add_left_eq_sub,← smul_sub] at hx
  have he := (M t).smul_mem ((t^2)⁻¹) hx
  rw [inv_smul_smul₀ (pow_ne_zero 2 ht)] at he
  exact he

theorem change_one (h : ∀ t : ℝ, u + t • v ∈ M t)
    (h' : ∀ t : ℝ, u + t^2 • w ∈ M t) : v ∈ special M := by
  have he : IsPoly (fun x : ℝ => x) := IsPoly.linear LinearMap.id
  refine ⟨fun t => v - t • w,(PMap.const _).sub (PMap.smul he (PMap.const _)),
    by simp,fun t ht => ?_⟩
  have hx := (M t).sub_mem (h t) (h' t)
  rw [add_sub_add_left_eq_sub,pow_two,mul_smul,← smul_sub] at hx
  simpa [inv_smul_smul₀ ht] using (M t).smul_mem t⁻¹ hx

end Circuit

end RankCompetition.TR05.Jet
