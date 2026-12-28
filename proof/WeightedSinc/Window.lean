module

public import DiscreteFourier.Triangle

@[expose] public section
namespace MultiplicationBudget.WeightedSinc
open Finset MeasureTheory DiscreteFourier
noncomputable section
open scoped ComplexConjugate

variable {A : Type} [Fintype A]

/-- A finite real-weighted law; unlike uniform Fintype means this accepts
the potentially irrational log-weighted lambda law exactly. -/
def fourier (w : A → ℝ) (x : A → ℤ) (t : ℝ) : ℂ :=
  ∑ i, (w i:ℂ)*tone (x i) t

def mass (w : A → ℝ) (x : A → ℤ) (a : ℤ) (M : ℝ) : ℝ :=
  ∑ i, if |((x i-a:ℤ):ℝ)| ≤ M then w i else 0

lemma fourier_continuous (w : A → ℝ) (x : A → ℤ) : Continuous (fourier w x) := by
  unfold fourier
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (tone_continuous _)

lemma weighted_inner (w : A → ℝ) (x : A → ℤ) (u y : ℝ) :
    (∫ t in Set.Icc (-u) u, fourier w x (t-y)) =
      ∑ i, (w i:ℂ)*short u (x i)*conj (tone (x i) y) := by
  simp only [fourier,tone_diff,mul_assoc]
  rw [integral_finsetSum univ (f:=fun i t => (w i:ℂ)*(tone (x i) t*conj (tone (x i) y))) (fun i _ => (continuous_const.mul ((tone_continuous _).mul continuous_const)).integrableOn_Icc)]
  apply sum_congr rfl
  intro i hi
  rw [integral_const_mul,integral_mul_const,short]

lemma weighted_triangle (w : A → ℝ) (x : A → ℤ) (u : ℝ) :
    (∫ y in Set.Icc (-u) u, ∫ t in Set.Icc (-u) u, fourier w x (t-y)) =
      ((∑ i, w i*‖short u (x i)‖^2:ℝ):ℂ) := by
  simp_rw [weighted_inner]
  rw [integral_finsetSum univ (f:=fun i y => (w i:ℂ)*short u (x i)*conj (tone (x i) y)) (fun i _ => (continuous_const.mul ((tone_continuous _).star)).integrableOn_Icc)]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul]
  apply sum_congr rfl
  intro i hi
  rw [integral_const_mul,integral_conj,square_identity,← mul_assoc,short]

lemma weighted_upper (w : A → ℝ) (x : A → ℤ) {u M : ℝ}
    (pu : 0 < u) (h : 2*u ≤ 1/(4*M)) :
    (∑ i, w i*‖short u (x i)‖^2) ≤
      (∫ t in FrequencyPacking.band M, ‖fourier w x t‖)*(2*u) := by
  have le := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := Set.Icc (-u) u) (by finiteness)
    (translated pu h (fourier_continuous w x))
  rw [weighted_triangle,Complex.norm_real,Real.norm_eq_abs,Real.volume_real_Icc,
    max_eq_left (by linarith),show u- -u = 2*u by ring] at le
  exact (le_abs_self _).trans le

lemma weighted_lower (w : A → ℝ) (x : A → ℤ) (a : ℤ) {u M : ℝ}
    (hw : ∀ i, 0 ≤ w i) (pu : 0 < u) (small : u*M ≤ 1/8) :
    mass w x a M*u^2 ≤ ∑ i, w i*‖short u (x i-a)‖^2 := by
  unfold mass
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  split
  next h =>
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pu.le (real_short pu small _ h) _) (hw i)
  next h =>
    rw [zero_mul]
    exact mul_nonneg (hw i) (sq_nonneg _)

lemma shifted (w : A → ℝ) (x : A → ℤ) (a : ℤ) (t : ℝ) :
    ‖fourier w (fun i => x i-a) t‖ = ‖fourier w x t‖ := by
  simp_rw [fourier,sub_eq_add_neg,tone_add,← mul_assoc,← sum_mul,norm_mul,tone_unit,mul_one]

/-- Weighted extension of the accepted uniform interval bound, with
exactly the same 16M constant and frequency band. -/
theorem interval_probability (w : A → ℝ) (x : A → ℤ) (a : ℤ) (M : ℝ)
    (hw : ∀ i, 0 ≤ w i) (pm : 0 < M) :
    mass w x a M ≤ 16*M*(∫ t in FrequencyPacking.band M, ‖fourier w x t‖) := by
  let u := 1/(8*M)
  have pu : 0 < u := by unfold u; positivity
  have small : u*M ≤ 1/8 := by unfold u; field_simp; norm_num
  have hshift : 2*u ≤ 1/(4*M) := by unfold u; field_simp; norm_num
  have h := weighted_upper w (fun i => x i-a) pu hshift
  simp_rw [shifted] at h
  apply le_of_mul_le_mul_right _ (pow_pos pu 2)
  refine ((weighted_lower w x a hw pu small).trans h).trans_eq ?_
  unfold u
  field_simp
  ring

/-- Original interval length M, arbitrary real left endpoint c. All integer
points in it lie within distance M from the integer ceiling of c. -/
def intervalMass (w : A → ℝ) (x : A → ℤ) (c M : ℝ) : ℝ :=
  ∑ i, if c ≤ (x i:ℝ) ∧ (x i:ℝ) ≤ c+M then w i else 0

theorem interval_length (w : A → ℝ) (x : A → ℤ) (c M : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hM : 0 < M) :
    intervalMass w x c M ≤ 16*M*(∫ t in FrequencyPacking.band M, ‖fourier w x t‖) := by
  apply le_trans _ (interval_probability w x ⌈c⌉ M hw hM)
  unfold mass intervalMass
  apply sum_le_sum
  intro i hi
  split
  next h =>
    have h₁ : ⌈c⌉ ≤ x i := Int.ceil_le.mpr h.1
    have h₂ : c ≤ (⌈c⌉:ℤ) := Int.le_ceil _
    have hz : |((x i-⌈c⌉:ℤ):ℝ)| ≤ M := by
      push_cast
      have hh : (⌈c⌉:ℤ) ≤ (x i:ℝ) := by exact_mod_cast h₁
      rw [abs_of_nonneg (sub_nonneg.mpr hh)]
      linarith [h.2]
    rw [ite_eq_left hz]
  next h =>
    split
    · exact hw i
    · exact le_rfl

end
end MultiplicationBudget.WeightedSinc
