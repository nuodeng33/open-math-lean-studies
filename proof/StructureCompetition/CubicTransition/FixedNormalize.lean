module

public import StructureCompetition.CubicTransition.FixedScale

/-!
# Normalization of surviving weights

Dropping the small positive corrections to the coefficients in (E)
leaves total weight ρ = x + (1-y). Replacing ζ by ρ^(1/t)ζ and the
scaled cost by ρc gives a weighted average with total weight one.
This step works even for a vanishing weight, without taking limits
of the optimizing integer splits.
-/

@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set Spacing CubicMenus

variable {t ζ x y c U V G ρ : ℝ}

lemma fixedTerm_rescale (ht : 1 ≤ t) (hζ : 0 ≤ ζ) (hρ : 0 < ρ) (hc : 0 ≤ c)
    (hU : 0 < U) :
    fixedTerm t (ρ^(1/t)*ζ) (ρ*c) U = ρ * fixedTerm t ζ c U := by
  have ht' : 0 < t := by linarith
  rw [fixedTerm, fixedTerm, mul_div_assoc, Real.mul_rpow hρ.le (by positivity),
    ← mul_add, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hρ.le,
    one_div_mul_cancel ht'.ne', Real.rpow_one]

lemma fixed_pair_max (ht : 1 ≤ t) (hζ : ζ ∈ Ico (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) (hc : 0 ≤ c) (hU : 0 < U) (hV : 0 < V)
    (hs : U+V ≤ G) (hm : x * fixedTerm t ζ c U + (1-x) * fixedTerm t ζ c V ≤ 1) :
    c ≤ G * fixedH t ζ x := by
  have hsum := add_pos hU hV
  have hsplit : U/(U+V) ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos hU hsum, (div_lt_one hsum).mpr (by linarith)⟩
  have hf : c/(U+V) ∈ fixedFeasible t ζ x := by
    refine ⟨div_nonneg hc hsum.le, _, hsplit, ?_⟩
    rw [fixedObjective, fixedTerm, fixedTerm,
      show 1 - U/(U+V) = V/(U+V) by field_simp; ring,
      div_div_div_cancel_right₀ hsum.ne', div_div_div_cancel_right₀ hsum.ne']
    exact hm
  exact ((div_le_iff₀' hsum).mp (fixedH_ge_of_feasible ht hζ hx hf)).trans
    (mul_le_mul_of_nonneg_right hs (fixedH_pos ht hζ hx).le)

/-- Necessary mass bound for a genuine interior gap. -/
theorem fixed_pair_upper (ht : 1 ≤ t) (hζ : 0 ≤ ζ) (hρ : 0 < ρ) (hZ : ρ^(1/t)*ζ < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (he : x+y = ρ)
    (hc : 0 ≤ c) (hU : 0 < U) (hV : 0 < V) (hs : U+V ≤ G)
    (hm : x * fixedTerm t ζ c U + y * fixedTerm t ζ c V ≤ 1) :
    c ≤ G * fixedH t (ρ^(1/t)*ζ) (x/ρ) / ρ := by
  have hZ' : ρ^(1/t)*ζ ∈ Ico (0:ℝ) 1 := ⟨by positivity, hZ⟩
  have hx' : x/ρ ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hx hρ.le, (div_le_one hρ).mpr (by linarith)⟩
  apply (le_div_iff₀' hρ).mpr
  apply fixed_pair_max ht hZ' hx' (mul_nonneg hρ.le hc) hU hV hs
  rw [fixedTerm_rescale ht hζ hρ hc hU, fixedTerm_rescale ht hζ hρ hc hV,
    show 1 - x/ρ = y/ρ by field_simp; linarith,
    ← mul_assoc, div_mul_cancel₀ _ hρ.ne', ← mul_assoc, div_mul_cancel₀ _ hρ.ne']
  exact hm

/-- Necessary mass bound for either outer interval, using exactly one
positive length. The full capacity is approached at x=0 or x=1. -/
theorem fixed_one_upper (ht : 1 ≤ t) (hζ : 0 ≤ ζ) (hρ : 0 < ρ) (hZ : ρ^(1/t)*ζ < 1)
    (hx : x = 0 ∨ x = ρ) (hc : 0 ≤ c) (hU : 0 < U) (hs : U ≤ G)
    (hm : ρ * fixedTerm t ζ c U ≤ 1) :
    c ≤ G * fixedH t (ρ^(1/t)*ζ) (x/ρ) / ρ := by
  have hZ' : ρ^(1/t)*ζ ∈ Ico (0:ℝ) 1 := ⟨by positivity, hZ⟩
  have hend : fixedH t (ρ^(1/t)*ζ) (x/ρ) = fixedCap t (ρ^(1/t)*ζ) := by
    rcases hx with rfl|rfl
    · rw [zero_div]
      exact (fixedH_endpoints ht hZ').1
    · rw [div_self hρ.ne']
      exact (fixedH_endpoints ht hZ').2
  rw [hend, le_div_iff₀' hρ]
  rw [← fixedTerm_rescale ht hζ hρ hc hU] at hm
  exact ((div_le_iff₀' hU).mp ((fixedTerm_le_one_iff ht hZ' (mul_nonneg hρ.le hc) hU).mp hm)).trans
    (mul_le_mul_of_nonneg_right hs (fixedCap_pos t hZ').le)

end StructureCompetition.CubicTransition
