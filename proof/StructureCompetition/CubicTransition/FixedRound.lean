module

public import StructureCompetition.CubicTransition.FixedScale

/-!
# Positive integer witnesses on the shrinking grid

The same rounding lemma supplies interior and one-sided lower bounds.
In the long-gap case a balanced pair of sufficiently large lengths has
both brackets at most one, independently of the endpoint positions.
-/

@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set Spacing CubicMenus

variable {t ζ x y c U V G : ℝ} {d k : ℕ → ℕ} {s : Role} {N u : ℕ}

/-- The loss on rounding a positive target down is less than one mesh
unit. In particular the rounded count eventually stays positive. -/
theorem fixed_round {δ : ℕ → ℝ} (hU : 0 < U)
    (hδ : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ i in atTop, 0 < δ i) :
    Tendsto (fun i => δ i * ⌊U/δ i⌋₊) atTop (𝓝 U) ∧
      ∀ᶠ i in atTop, 0 < ⌊U/δ i⌋₊ := by
  have h₁ : ∀ᶠ i in atTop, U-δ i ≤ δ i * ⌊U/δ i⌋₊ := by
    filter_upwards [hp] with i hi
    have h := (div_lt_iff₀' hi).mp (Nat.lt_floor_add_one (U/δ i))
    linarith
  have h₂ : ∀ᶠ i in atTop, δ i * ⌊U/δ i⌋₊ ≤ U := by
    filter_upwards [hp] with i hi
    exact (le_div_iff₀' hi).mp (Nat.floor_le (div_nonneg hU.le hi.le))
  have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun i => U-δ i) atTop (𝓝 U) by simpa using hδ.const_sub U)
    tendsto_const_nhds h₁ h₂
  refine ⟨ht, ?_⟩
  filter_upwards [ht.eventually_const_lt hU] with i hi
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, mul_zero] at hi
  exact lt_irrefl _ hi

/-- Fix the lengths before taking the sequence limit. Strict spare length
and strict spare mass survive perturbation and rounding. -/
theorem fixed_spare_split (ht : 1 ≤ t) (hζ : ζ ∈ Ico (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) (hc : 0 < c) (hlt : c < G * fixedH t ζ x) :
    ∃ U V : ℝ, 0 < U ∧ 0 < V ∧ U+V < G ∧
      x * fixedTerm t ζ c U + (1-x) * fixedTerm t ζ c V < 1 := by
  have hh := fixedH_pos ht hζ hx
  obtain ⟨g, hg, hg'⟩ := exists_between ((div_lt_iff₀ hh).mpr hlt)
  have hg0 := (div_pos hc hh).trans hg
  have hc' := (div_lt_iff₀' hg0).mpr ((div_lt_iff₀ hh).mp hg)
  obtain ⟨a, ha, hF⟩ := fixedH_slack ht hζ hx (div_nonneg hc.le hg0.le) hc'
  refine ⟨g*a, g*(1-a), mul_pos hg0 ha.1, mul_pos hg0 (sub_pos.mpr ha.2), ?_, ?_⟩
  · linarith
  · unfold fixedObjective fixedTerm at hF
    rwa [div_div, div_div] at hF

lemma fixed_term_limit {L : ℕ → ℝ} (ht : 1 ≤ t) (hU : 0 < U)
    (hL : Tendsto L atTop (𝓝 U)) (ζ c : ℝ) :
    Tendsto (fun i => fixedTerm t ζ c (L i)) atTop (𝓝 (fixedTerm t ζ c U)) := by
  have ht' : 0 < t := by linarith
  exact (((tendsto_const_nhds (x := c)).div hL hU.ne').rpow_const
    (Or.inr (one_div_pos.mpr ht').le) |>.const_add ζ).rpow_const (Or.inr ht'.le)

/-- On a long gap one can pay for two equal positive blocks, even at
the walls. The remaining coefficients have sum at most one. -/
theorem fixed_balanced_bound (ht : 1 ≤ t) (hζ : ζ ∈ Ico (0:ℝ) 1)
    (hd : 0 < d N) (hk : 0 < k N)
    (he : (fixedProblem d k t ζ).Edge N s x y) (hxy : x < y) (hc : 0 < c)
    (hu : 0 < u) (hU : (k N:ℝ)/d N * u = U)
    (hs : U+U ≤ (k N:ℝ) * (y-x)) (hl : c / fixedCap t ζ < U) :
    c ≤ (fixedProblem d k t ζ).cost N s x y := by
  have hcap := fixedCap_pos t hζ
  have hU' := (div_pos hc hcap).trans hl
  have ht₁ := (fixedTerm_le_one_iff ht hζ hc.le hU').mpr
    ((div_le_iff₀' hU').mpr ((div_lt_iff₀ hcap).mp hl).le)
  obtain ⟨hx,_,hy⟩ := (fixedProblem d k t ζ).edge_bounds _ he
  refine fixed_pair_bound ht hζ.1 hd hk he hxy hc hu hu hU hU hs ?_
  have hk' : (0:ℝ) < k N := by positivity
  have hsum := (div_le_iff₀' hk').mpr hs
  rw [add_div] at hsum
  rw [← add_mul]
  exact (mul_le_of_le_one_right
    (add_nonneg (add_nonneg hx (by positivity)) (add_nonneg (sub_nonneg.mpr hy) (by positivity)))
    ht₁).trans (by linarith)

end StructureCompetition.CubicTransition
