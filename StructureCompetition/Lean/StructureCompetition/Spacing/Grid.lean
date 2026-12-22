module

public import StructureCompetition.Spacing.Core

/-!
# Arbitrary fine grids and the integer grid

The mesh assumption is stated in the same scale as the edge law.
Rounding to the left integer neighbor loses at most one grid unit.
-/

@[expose] public section

namespace StructureCompetition.Spacing

open Filter Topology Set MeasureTheory

/-- The normalized integer grid of denominator d. Use positive denominators. -/
noncomputable def integerGrid (d : ℕ) : Finset ℝ :=
  (Finset.range (d+1)).image (fun i : ℕ => (i : ℝ) / d)

lemma mem_integerGrid {x : ℝ} {d : ℕ} :
    x ∈ integerGrid d ↔ ∃ i : ℕ, i ≤ d ∧ (i : ℝ)/d = x := by
  simp only [integerGrid, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]

lemma integerGrid_walls {d : ℕ} (hd : 0 < d) : 0 ∈ integerGrid d ∧ 1 ∈ integerGrid d :=
  ⟨mem_integerGrid.mpr ⟨0, Nat.zero_le _, by simp⟩,
    mem_integerGrid.mpr ⟨d, le_rfl, div_self (by positivity)⟩⟩

lemma integerGrid_bounds {x : ℝ} {d : ℕ} (hd : 0 < d) (hx : x ∈ integerGrid d) :
    x ∈ Icc (0:ℝ) 1 := by
  obtain ⟨j, hj, rfl⟩ := mem_integerGrid.mp hx
  exact ⟨by positivity, (div_le_one (by positivity : (0:ℝ) < d)).mpr (by exact_mod_cast hj)⟩

theorem integerGrid_round {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ y ∈ integerGrid d, y ∈ Icc (0:ℝ) 1 ∧ |y-x| ≤ 1 / (d:ℝ) := by
  let j := ⌊x*d⌋₊
  have hd' : (0:ℝ) < d := by positivity
  have h₁ : (j:ℝ) ≤ x*d := Nat.floor_le (mul_nonneg hx.1 hd'.le)
  have h₂ : x*d < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hj : j ≤ d := by
    exact_mod_cast (h₁.trans (mul_le_of_le_one_left hd'.le hx.2))
  have hg : (j:ℝ)/d ∈ integerGrid d := mem_integerGrid.mpr ⟨j, hj, rfl⟩
  refine ⟨_, hg, integerGrid_bounds hd hg, ?_⟩
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hd').mpr h₁)),
    sub_le_iff_le_add, ← add_div, le_div_iff₀ hd']
  linarith

namespace Fine

variable {P : Problem}

theorem real_grow (h : Fine P) : Tendsto (fun N => (P.k N : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp h.grow

lemma large (h : Fine P) (δ : ℝ) (hδ : 0 < δ) (A : ℝ) :
    ∀ᶠ N in atTop, A < (P.k N : ℝ)*δ := by
  filter_upwards [h.real_grow.eventually_gt_atTop (A/δ)] with N hN
  exact (div_lt_iff₀ hδ).mp hN

/-- A conventional mesh estimate implies the scaled rounding formulation. -/
theorem of_mesh (hk : Tendsto P.k atTop atTop)
    (hm : ∀ᶠ N in atTop, P.minCount N ≤ P.k N)
    (hw : ∀ᶠ N in atTop, 0 ∈ P.grid N ∧ 1 ∈ P.grid N)
    (δ : ℕ → ℝ) (hδ : Tendsto (fun N => (P.k N : ℝ) * δ N) atTop (𝓝 0))
    (hround : ∀ᶠ N in atTop, ∀ x ∈ Icc (0:ℝ) 1,
      ∃ y ∈ P.grid N, y ∈ Icc (0:ℝ) 1 ∧ |y-x| ≤ δ N) : Fine P := by
  refine ⟨hk, hm, hw, fun ε hε => ?_⟩
  filter_upwards [hround, hδ.eventually (gt_mem_nhds hε)] with N hr hN x hx
  obtain ⟨y, hy, hz, hd⟩ := hr x hx
  exact ⟨y, hy, hz, (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)).trans (le_of_lt hN)⟩

/-- For the integer grid, k/d → 0 is sufficient. The denominator is
required to be eventually positive to rule out division by zero. -/
theorem of_integer (d : ℕ → ℕ) (hk : Tendsto P.k atTop atTop)
    (hm : ∀ᶠ N in atTop, P.minCount N ≤ P.k N)
    (hd : ∀ᶠ N in atTop, 0 < d N)
    (hg : ∀ᶠ N in atTop, P.grid N = integerGrid (d N))
    (hkd : Tendsto (fun N => (P.k N : ℝ) / d N) atTop (𝓝 0)) : Fine P := by
  refine of_mesh hk hm ?_ (fun N => 1 / (d N:ℝ)) ?_ ?_
  · filter_upwards [hg, hd] with N he hn
    rw [he]
    exact integerGrid_walls hn
  · simpa only [← mul_div_assoc, mul_one] using hkd
  · filter_upwards [hg, hd] with N he hn
    rw [he]
    exact fun _ hx => integerGrid_round hn hx

end Fine

end StructureCompetition.Spacing
