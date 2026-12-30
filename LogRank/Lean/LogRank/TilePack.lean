module

public import LogRank.TileVol
public import LogRank.TileDigits
public import LogRank.TileIncrement

/-! Compare the accumulated price of binary digits with a lattice volume bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tile

open Finset Module Real

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {L : Submodule ℤ E} {a : ℕ → ℕ} {R D : ℝ}

def yieldAt (L : Submodule ℤ E) (j : ℕ) : ℝ :=
  price L (j + 1) - price L j - (2 / 3 : ℝ) ^ j * ((dim L : ℝ) * log 2)

private theorem geom_two_thirds_le (m : ℕ) : (∑ j ∈ range m, (2 / 3 : ℝ) ^ j) ≤ 3 := by
  linarith only [geom_sum_mul (2 / 3 : ℝ) m, pow_nonneg (by norm_num : 0 ≤ (2 / 3 : ℝ)) m]

omit [InnerProductSpace ℝ E] in
/-- Control the radius at the same dyadic scale used in the lattice count. -/
private theorem pack_radius {m : ℕ} {y : E} (hR : 0 < R) (hD : 0 < D)
    (ha : (∑ j ∈ range m, (a j : ℝ) / 4 ^ j) ≤ D)
    (hy : ‖y‖ ^ 2 ≤ R ^ 2 / 4 * (4 : ℝ) ^ m * ∑ j ∈ range m, (a j : ℝ) / 4 ^ j) :
    ‖y‖ ≤ 2 ^ m * (R * sqrt D) := by
  apply le_of_sq_le_sq _ (by positivity)
  have hfour : ((2 : ℝ) ^ m) ^ 2 = (4 : ℝ) ^ m := by
    rw [pow_right_comm]
    norm_num
  calc
    _ ≤ R ^ 2 / 4 * (4 : ℝ) ^ m * D :=
      hy.trans (mul_le_mul_of_nonneg_left ha (by positivity))
    _ ≤ R ^ 2 * (4 : ℝ) ^ m * D :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_self (by positivity) (by norm_num)) (by positivity)) hD.le
    _ = _ := by rw [mul_pow, hfour, mul_pow R, Real.sq_sqrt hD.le]; ring

variable [FiniteDimensional ℝ E]

/-- The finite geometric loss is at most three bits per dimension. -/
theorem Weak.yield_sum_ge (h : Weak L) (b : Basis (Fin (dim L)) ℤ L)
    (hi : LinearIndependent ℝ (fun i => (b i : E))) (m : ℕ) :
    (dim L : ℝ) * (m * log 2) ≤
      (∑ j ∈ range m, yieldAt L j) + log (mass fun i => (b i : E)) +
        dim L * ((3 : ℕ) * log 2) := by
  have hp := h.bid m (fun i => (b i).property) hi
  have hg := mul_le_mul_of_nonneg_right (geom_two_thirds_le m)
    (show 0 ≤ (dim L : ℝ) * log 2 by positivity)
  unfold yieldAt
  rw [sum_sub_distrib, sum_range_sub, h.first, sub_zero, ← sum_mul]
  push_cast
  linarith only [hp, hg]

/-- The covolume factor in the count compensates the basis mass in the price. -/
theorem Weak.yield_count_ge (h : Weak L) (b : Basis (Fin (dim L)) ℤ L)
    (hi : LinearIndependent ℝ (fun i => (b i : E))) {m : ℕ} {c : ℝ}
    (hc : exp (∑ j ∈ range m, yieldAt L j) ≤ c) :
    ((2 : ℝ) ^ m) ^ dim L ≤ c * mass (fun i => (b i : E)) * 8 ^ dim L := by
  have he := Real.exp_le_exp.mpr (h.yield_sum_ge b hi m)
  rw [Real.exp_natCast_mul, Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
    Real.exp_add, Real.exp_add, Real.exp_log (mass_pos hi),
    Real.exp_natCast_mul, Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
    show (2 : ℝ) ^ 3 = 8 by norm_num] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (mass_nonneg _)) (by positivity))

/-- A uniform sequence of digit packings bounds the real dimension of the lattice. -/
theorem pack_le (h : Weak L) (b : Basis (Fin (dim L)) ℤ L)
    (hi : LinearIndependent ℝ (fun i => (b i : E))) (hR : 0 < R) (hD : 0 < D)
    (ha : ∀ m : ℕ, (∑ j ∈ range m, (a j : ℝ) / 4 ^ j) ≤ D)
    (hh : ∀ m : ℕ, ∃ S : Finset E, exp (∑ j ∈ range m, yieldAt L j) ≤ (S.card : ℝ) ∧
      ∀ y ∈ S, y ∈ L ∧
        ‖y‖ ^ 2 ≤ R ^ 2 / 4 * (4 : ℝ) ^ m * ∑ j ∈ range m, (a j : ℝ) / 4 ^ j) :
    (dim L : ℝ) ≤ 2 ^ 18 * R ^ 2 * D := by
  by_cases hn : dim L = 0
  · rw [hn, Nat.cast_zero]
    positivity
  obtain ⟨m, hm⟩ := (eventually_card_mul_gram_le L b
    (show 0 < R * sqrt D by positivity)).exists
  obtain ⟨S, hc, hs⟩ := hh m
  have hv := hm S (fun y hy => ⟨(hs y hy).1, pack_radius hR hD (ha m) (hs y hy).2⟩)
  have hl := h.yield_count_ge b hi hc
  have hsqrt : sqrt (dim L) ≤ 512 * R * sqrt D := by
    apply le_of_pow_le_pow_left₀ hn (by positivity)
    apply le_of_mul_le_mul_left _ (show 0 < ((2 : ℝ) ^ m) ^ dim L by positivity)
    apply (mul_le_mul_of_nonneg_right hl (pow_nonneg (sqrt_nonneg _) _)).trans
    rw [mul_right_comm ((S.card : ℝ) * _)]
    apply (mul_le_mul_of_nonneg_right hv (show 0 ≤ (8 : ℝ) ^ dim L by positivity)).trans
    rw [← mul_pow, ← mul_pow]
    exact le_of_eq (congrArg (fun t : ℝ => t ^ dim L) (by ring))
  have hsq := pow_le_pow_left₀ (sqrt_nonneg _) hsqrt 2
  rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hD.le, mul_pow] at hsq
  norm_num at hsq ⊢
  exact hsq

end LogRank.Tile

