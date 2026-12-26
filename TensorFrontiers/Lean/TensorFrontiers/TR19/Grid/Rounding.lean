module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Rounding a unit vector to a bounded integer direction

For a unit vector with `N` coordinates, round `K x` away from zero. The
integer vector has length between `K` and `K + N`. After normalization its
coordinate error is bounded by `(N + 1) / K`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TensorFrontiers.TR19.Grid

variable {ι : Type} [Fintype ι]

/-- Length of an integer array, regarded as a real vector. -/
def length (z : ι → ℤ) : ℝ := Real.sqrt (∑ i, (z i : ℝ) ^ 2)

/-- Direction of an integer array. Only nonzero arrays enter the finite search. -/
def direction (z : ι → ℤ) : ι → ℝ := fun i => (z i : ℝ) / length z

theorem length_sq (z : ι → ℤ) : length z ^ 2 = ∑ i, (z i : ℝ) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem length_pos (z : ι → ℤ) (hz : z ≠ 0) : 0 < length z := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  have hi' : (z i : ℝ) ≠ 0 := by exact_mod_cast (show z i ≠ 0 from hi)
  exact Real.sqrt_pos.mpr
    (Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi'⟩)

theorem direction_unit (z : ι → ℤ) (hz : z ≠ 0) : ∑ i, direction z i ^ 2 = 1 := by
  simp_rw [direction, div_pow, ← Finset.sum_div, ← length_sq]
  exact div_self (pow_ne_zero _ (length_pos z hz).ne')

theorem abs_le_unit {x : ι → ℝ} (hx : ∑ i, x i ^ 2 = 1) (i : ι) : |x i| ≤ 1 := by
  apply (sq_le_one_iff_abs_le_one _).mp
  exact (Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)).trans_eq hx

/-- Round a real scalar away from zero, leaving zero fixed. -/
private def away (x : ℝ) : ℤ := if 0 ≤ x then ⌈|x|⌉ else -⌈|x|⌉

private theorem abs_away (x : ℝ) : |away x| = ⌈|x|⌉ := by
  unfold away
  split <;> simp [abs_of_nonneg (Int.ceil_nonneg (abs_nonneg x))]

private theorem away_gap (x : ℝ) : |(away x : ℝ) - x| ≤ 1 := by
  have hle := Int.le_ceil |x|
  have hlt := Int.ceil_lt_add_one |x|
  unfold away
  split
  · rename_i hx
    rw [abs_of_nonneg hx] at hle hlt ⊢
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · rename_i hx
    rw [abs_of_neg (lt_of_not_ge hx)] at hle hlt
    rw [Int.cast_neg, abs_of_neg (lt_of_not_ge hx)]
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private theorem away_mono (x : ℝ) : |x| ≤ |(away x : ℝ)| := by
  rw [← Int.cast_abs, abs_away]
  exact Int.le_ceil _

private theorem sq_gap {K : ℕ} {x : ℝ} (hx : |x| ≤ (K : ℝ)) :
    (away x : ℝ) ^ 2 ≤ x ^ 2 + 2 * K := by
  have hx' : |(away x : ℝ)| ≤ (K : ℝ) := by
    have : |away x| ≤ (K : ℤ) := by
      rw [abs_away, Int.ceil_le, Int.cast_natCast]
      exact hx
    exact_mod_cast this
  have hg := (abs_sub_abs_le_abs_sub (away x : ℝ) x).trans (away_gap x)
  have h := mul_le_mul hg (add_le_add hx' hx)
    (add_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
  nlinarith [sq_abs (away x : ℝ), sq_abs x]

private theorem length_bounds (K : ℕ) {x : ι → ℝ} (hx : ∑ i, x i ^ 2 = 1) :
    (K : ℝ) ≤ length (fun i => away (K * x i)) ∧
    length (fun i => away (K * x i)) ≤ K + (Fintype.card ι : ℝ) := by
  have hscale : ∑ i, ((K : ℝ) * x i) ^ 2 = (K : ℝ) ^ 2 := by
    simp_rw [mul_pow, ← Finset.mul_sum, hx, mul_one]
  have hcoord (i : ι) : |(K : ℝ) * x i| ≤ K := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (abs_le_unit hx i)
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [← hscale]
    exact Finset.sum_le_sum fun i _ => sq_le_sq.mpr (away_mono _)
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    apply le_trans (Finset.sum_le_sum (fun i _ => sq_gap (hcoord i)))
    rw [Finset.sum_add_distrib, hscale]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    nlinarith [sq_nonneg (Fintype.card ι : ℝ)]

/-- The finite grid contains a direction close to every unit real vector. -/
theorem round_unit (K : ℕ) (hK : 1 ≤ K) {x : ι → ℝ} (hx : ∑ i, x i ^ 2 = 1) :
    ∃ z : ι → ℤ, z ≠ 0 ∧ (∀ i, |z i| ≤ K) ∧
      ∀ i, |direction z i - x i| ≤ ((Fintype.card ι : ℝ) + 1) / K := by
  let z : ι → ℤ := fun i => away (K * x i)
  obtain ⟨hl,hu⟩ := length_bounds K hx
  have hK' : (0 : ℝ) < K := by exact_mod_cast (show 0 < K from hK)
  have hpos : 0 < length z := hK'.trans_le hl
  have hz : z ≠ 0 := by
    intro hz
    rw [hz] at hpos
    simp [length] at hpos
  refine ⟨z, hz, ?_, ?_⟩
  · intro i
    rw [show z i = away (K * x i) from rfl, abs_away, Int.ceil_le, Int.cast_natCast,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (abs_le_unit hx i)
  · intro i
    have hdir := abs_le_unit (direction_unit z hz) i
    have hz' : length z * direction z i = z i := mul_div_cancel₀ _ hpos.ne'
    have hr : |(K : ℝ) - length z| ≤ Fintype.card ι := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hl)]
      exact sub_le_iff_le_add'.mpr hu
    have herr : (K : ℝ) * (direction z i - x i) =
        (K - length z) * direction z i + ((z i : ℝ) - K * x i) := by
      rw [← hz']
      ring
    rw [le_div_iff₀ hK', mul_comm, ← abs_of_nonneg hK'.le, ← abs_mul, herr]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hdir).trans hr)
      (away_gap _)

end TensorFrontiers.TR19.Grid
