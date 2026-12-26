module

public import TensorFrontiers.TR19.Grid.Counting
public import TensorFrontiers.TR19.Grid.Range
public import TensorFrontiers.TR19.Grid.Resolution

/-!
# TR-19. A finite rational selector for the squared approximation ratio

At each positive resolution `K`, minimize over nonzero integer tensors and
maximize over tuples of nonzero integer vectors with all entries in `[-K,K]`.
For `N = ∏ i, n i`, the error is at most `2N (N + 1 + ∑ i, (n i + 1)) / K`.
The formula uses only rational arithmetic after the box size has been fixed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TensorFrontiers.TR19

open Grid

variable {d : ℕ} (n : Fin d → ℕ) (hn : ∀ i, 0 < n i)

include hn

/-- Round a continuous minimizer, testing every possible grid input against it. -/
private theorem grid_upper (K : ℕ) (hK : 1 ≤ K) :
    (gK n K : ℝ) - tau n ^ 2 ≤ (gridConstant n : ℝ) / K := by
  obtain ⟨T,hT,hmin⟩ := tau_attained n hn
  obtain ⟨A,hA,hclose⟩ := tensor_approx n K hK hT
  obtain ⟨y,hy,hge⟩ := exists_input_ge n K hA (inputs_nonempty n hn K hK)
  have hu := inputs_unit n hy
  have h1 : (gK n K : ℝ) ≤ contract n (direction A) (directions n y) ^ 2 := by
    rw [← score_eq]
    exact Rat.cast_le.mpr hge
  have h2 : contract n T (directions n y) ^ 2 ≤ tau n ^ 2 := by
    have h := abs_contract_le_spectral n hn T _ hu
    rw [hmin] at h
    exact sq_le_sq.mpr (h.trans (le_abs_self _))
  have hgap := squared_error n K (tensor_unit n hA) hT hu hu hclose
    (fun _ _ => by rw [sub_self, abs_zero]; positivity)
  exact (sub_le_sub h1 h2).trans ((le_abs_self _).trans hgap)

/-- For a minimizing grid tensor, round its maximizing continuous inputs. -/
private theorem grid_lower (K : ℕ) (hK : 1 ≤ K) :
    tau n ^ 2 - (gK n K : ℝ) ≤ (gridConstant n : ℝ) / K := by
  obtain ⟨A,hA,hle⟩ := exists_tensor_le n K (tensors_nonempty n hn K hK)
  have hu := tensor_unit n hA
  obtain ⟨x,hx,hmax⟩ := spectral_attained n hn (direction A)
  obtain ⟨y,hy,hclose⟩ := inputs_approx n K hK hx
  have h1 : tau n ^ 2 ≤ contract n (direction A) x ^ 2 := by
    have h : tau n ≤ spectral n (direction A) := by
      simpa [hu] using (tau_isGreatest n hn).1 (direction A)
    rw [sq_le_sq, abs_of_nonneg (tau_pos n hn).le, hmax]
    exact h
  have h2 : contract n (direction A) (directions n y) ^ 2 ≤ (gK n K : ℝ) := by
    rw [← score_eq]
    exact Rat.cast_le.mpr (hle y hy)
  have hgap := squared_error n K hu hu (inputs_unit n hy) hx
    (fun _ => by rw [sub_self, abs_zero]; positivity) hclose
  rw [abs_sub_comm] at hgap
  exact (sub_le_sub h1 h2).trans ((le_abs_self _).trans hgap)

/-- Uniform explicit error estimate for the rational finite search. -/
theorem grid_error (K : ℕ) (hK : 1 ≤ K) :
    |(gK n K : ℝ) - tau n ^ 2| ≤ (gridConstant n : ℝ) / K :=
  abs_sub_le_iff.mpr ⟨grid_upper n hn K hK, grid_lower n hn K hK⟩

theorem grid_error_lt (K : ℕ) (hK : 1 ≤ K) {ε : ℝ}
    (h : (gridConstant n : ℝ) < ε * K) : |(gK n K : ℝ) - tau n ^ 2| < ε := by
  have hk : (0 : ℝ) < K := by exact_mod_cast (show 0 < K from hK)
  exact (grid_error n hn K hK).trans_lt ((div_lt_iff₀ hk).mpr h)

/-- Every candidate separated by more than twice the certified error is farther
from the grid value than the exact squared ratio. -/
theorem grid_strict_nearest (K : ℕ) (hK : 1 ≤ K) (r : ℝ)
    (hr : 2 * ((gridConstant n : ℝ) / K) < |r - tau n ^ 2|) :
    |(gK n K : ℝ) - tau n ^ 2| < |(gK n K : ℝ) - r| := by
  have ht := abs_sub_le r (gK n K : ℝ) (tau n ^ 2)
  rw [abs_sub_comm r (gK n K : ℝ)] at ht
  linarith [grid_error n hn K hK]

/-- The squared optimum is the limit of finite rational minima of maxima. -/
theorem grid_tendsto :
    Filter.Tendsto (fun K : ℕ => (gK n K : ℝ)) Filter.atTop (nhds (tau n ^ 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨L,hL⟩ := exists_nat_gt ((gridConstant n : ℝ) / ε)
  refine ⟨max 1 L, ?_⟩
  intro K hK
  obtain ⟨hK,hLK⟩ := max_le_iff.mp hK
  rw [Real.dist_eq]
  apply grid_error_lt n hn K hK
  rw [mul_comm]
  exact (div_lt_iff₀ hε).mp (hL.trans_le (by exact_mod_cast hLK))

/-- A rational separation bound gives a rational interval containing exactly the
desired candidate. The separation condition is only needed for distinct values. -/
theorem grid_isolates (δ : ℚ) (hδ : 0 < δ) (r : ℝ)
    (hsep : r ≠ tau n ^ 2 → (δ : ℝ) ≤ |r - tau n ^ 2|) :
    r ∈ Set.Icc (leftEndpoint n (resolution n δ) : ℝ) (rightEndpoint n (resolution n δ) : ℝ) ↔
      r = tau n ^ 2 := by
  rw [mem_interval]
  have hK := resolution_pos n δ
  constructor
  · intro h
    by_contra hne
    have hmargin := (margin n δ hδ).trans_le (hsep hne)
    have ht := abs_sub_le r (gK n (resolution n δ) : ℝ) (tau n ^ 2)
    rw [abs_sub_comm r (gK n (resolution n δ) : ℝ)] at ht
    linarith [grid_error n hn _ hK]
  · rintro rfl
    exact grid_error n hn _ hK

end TensorFrontiers.TR19
