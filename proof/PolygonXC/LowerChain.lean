module

public import PolygonXC.Lower
import Mathlib.Data.Finset.Sort

/-!
# Square-root order is necessary for lower slacks

The tangent at abscissa `x j` on a parabola gives the column of squared distances to
`x j`. Sorting an independent family therefore yields strict chains on which every
nonnegative row representation requires at least `2 √n - 3` coordinates.
-/

@[expose] public section
set_option autoImplicit false

namespace PolygonXC

theorem increasing_independent_exists (n : ℕ) :
    ∃ x : Fin n → ℝ, StrictMono x ∧ AlgebraicIndependent ℚ x := by
  classical
  obtain ⟨t, ht⟩ := independent_exists n
  let s := Finset.univ.image t
  have hs : s.card = n :=
    (Finset.card_image_of_injective _ ht.injective).trans (by simp)
  let x := s.orderEmbOfFin hs
  have hx (i : Fin n) : ∃ j, t j = x i := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (s.orderEmbOfFin_mem hs i)
    exact ⟨j, hj⟩
  choose f hf using hx
  have he : t ∘ f = x := funext hf
  have hinj : Function.Injective f := by
    intro i j hij
    exact x.injective ((hf i).symm.trans ((congrArg t hij).trans (hf j)))
  exact ⟨x, x.strictMono, he ▸ ht.comp f hinj⟩

theorem parabola_chain {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) :
    Chain x (fun i ↦ x i ^ 2) := by
  refine ⟨hx, fun i j k hij hjk ↦ ?_⟩
  have hp := mul_pos (mul_pos (sub_pos.mpr (hx hij)) (sub_pos.mpr (hx hjk)))
    (sub_pos.mpr (hx (hij.trans hjk)))
  linarith only [hp]

/-- Restrict the full slack family to the tangent lines at the samples. -/
theorem distance_width_of_parabola {n r : ℕ} (x : Fin n → ℝ)
    (h : Width (lowerSlack x (fun i ↦ x i ^ 2)) r) :
    Width (fun i j ↦ (x i - x j) ^ 2) r := by
  obtain ⟨U, hU, hcol⟩ := h
  refine ⟨U, hU, fun j ↦ ?_⟩
  have heq (i : Fin n) :
      lineVal x (fun k ↦ x k ^ 2) i (2 * x j, x j ^ 2) = (x i - x j) ^ 2 := by
    unfold lineVal
    ring
  obtain ⟨c, hc, hrep⟩ := hcol ⟨(2 * x j, x j ^ 2), fun i ↦ (heq i).symm ▸ sq_nonneg _⟩
  exact ⟨c, hc, fun i ↦ (heq i).symm.trans (hrep i)⟩

/-- Worst-case lower bound in the exact model of `ChainBound`. -/
theorem chain_width_lower_exists (n : ℕ) :
    ∃ x y : Fin n → ℝ, Chain x y ∧
      ∀ r, Width (lowerSlack x y) r → 4 * n ≤ (r + 3) ^ 2 := by
  obtain ⟨x, hx, hi⟩ := increasing_independent_exists n
  exact ⟨x, _, parabola_chain hx, fun _ h ↦
    distance_lower_four x hi (distance_width_of_parabola x h)⟩

/-- A uniform square-root bound for the chain model has leading constant at least two. -/
theorem chainBound_ge_two {C : ℝ} (h : ChainBound C) : 2 ≤ C := by
  by_contra! hC
  obtain ⟨m, hm⟩ := exists_nat_gt (3 / (2 - C))
  have hbig := (div_lt_iff₀ (sub_pos.mpr hC)).mp hm
  obtain ⟨x, y, hc, hl⟩ := chain_width_lower_exists (m ^ 2)
  obtain ⟨r, hr, hw⟩ := h (m ^ 2) x y hc
  have hsize : 2 * m ≤ r + 3 := by
    rw [← Nat.pow_le_pow_iff_left (by decide : 2 ≠ (0 : ℕ)), mul_pow]
    exact hl r hw
  have hsize' : 2 * (m : ℝ) ≤ r + 3 := by exact_mod_cast hsize
  rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg m)] at hr
  linarith only [hbig, hsize', hr]

end PolygonXC
