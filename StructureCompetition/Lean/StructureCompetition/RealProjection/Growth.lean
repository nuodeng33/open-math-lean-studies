module

public import StructureCompetition.RealProjection.Cutoff

/-! Uniform power bounds for feasible semialgebraic cost thresholds. -/
@[expose] public section
namespace StructureCompetition.RealProjection
open Polynomial Set Filter Topology
open scoped Polynomial
noncomputable section

variable {P : ℝ → ℝ → Prop}

theorem Semi.power_bound
    (h : Semi (fun z : ℝ × ℝ => P z.1 z.2))
    (mono : ∀ {ε δ C D : ℝ}, ε ≤ δ → C ≤ D → P ε C → P δ D)
    (exists_cost : ∀ ε : ℝ, 0 < ε → ∃ C, P ε C) :
    ∃ (D : ℝ) (n : ℕ), 1 ≤ D ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → P ε (D/ε^n) := by
  obtain ⟨S,hS⟩ := h
  obtain ⟨n,c,hc,hsmall⟩ := finite_cutoff S
  obtain ⟨u,hu,hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hsmall
  obtain ⟨d,hd⟩ := exists_cost u hu
  have hmax : 1 ≤ max c d := hc.trans (le_max_left c d)
  refine ⟨max c d,n,hmax,?_⟩
  intro ε he he'
  rcases le_total ε u with h|h
  · obtain ⟨t,ht⟩ := exists_cost ε he
    have hst : StableAt S ε (c/ε^n) := hs ⟨he,h⟩
    have ha := hst (max t (c/ε^n)) (le_max_right _ _) (max c d/ε^n)
      (larger_cutoff hmax (le_max_left _ _) le_rfl ⟨he,he'⟩)
    exact (hS _ _ ha).mp (mono le_rfl (le_max_left _ _) ht)
  have hle := larger_cutoff hmax (le_max_right _ _) (Nat.zero_le n) ⟨he,he'⟩
  rw [pow_zero,div_one] at hle
  exact mono h hle hd

end

end StructureCompetition.RealProjection
