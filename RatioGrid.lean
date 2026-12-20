module
public import Dominance
@[expose] public section

/-! Certified dyadic lower sums of signed readout mass. Index k encodes
the k rightmost of J=128 equal cells on [0,1]. Every integer floor goes
down; no floating-point comparison occurs. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry

theorem pi_bound : π ≤ 22/7 := by linarith only [Real.pi_lt_d4]

def scale : ℕ := 2^76

def step (j : ℕ) : ℕ :=
  (7 * 128^3 * scale) / (11 * (128^2 + j^2)^2)

def accum : ℕ → ℕ
  | 0 => 0
  | k+1 => step (128-k) + accum k

theorem step_lower (j : ℕ) :
    (step j : ℝ)/scale ≤ (2/π) * (radial (j/128)* (1/128)) := by
  have hs : (0:ℝ) < scale := by unfold scale;positivity
  have hl : (step j : ℝ) * (11 * (128^2 + (j:ℝ)^2)^2) ≤ 7 * 128^3 * (scale:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (7 * 128^3 * scale) (11 * (128^2 + j^2)^2)
  have hp : (7:ℝ)/11 ≤ 2/π := by rw [le_div_iff₀ pi_pos]; linarith only [pi_bound]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (mul_nonneg (radial_nn _) (by norm_num)))
  unfold radial
  field_simp
  linarith only [hl]

theorem radial_antitone {z w : ℝ} (hz : 0 ≤ z) (hw : z ≤ w) : radial w ≤ radial z := by
  unfold radial
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
    (add_le_add (le_refl (1:ℝ)) (pow_le_pow_left₀ hz hw 2)) 2)

def level (k : ℕ) : ℝ := ((128-k:ℕ) : ℝ) / 128

theorem level_bounds {k : ℕ} (_hk : k ≤ 128) : 0 ≤ level k ∧ level k ≤ 1 := by
  unfold level
  constructor
  · positivity
  · have h : ((128-k : ℕ) : ℝ) ≤ 128 := by exact_mod_cast (Nat.sub_le 128 k)
    linarith

theorem accum_integral (k : ℕ) (hk : k ≤ 128) :
    (accum k : ℝ)/scale ≤ 2/π * ∫ z in level k..1, radial z := by
  induction k with
  | zero => norm_num [level,accum]
  | succ k ih =>
    have h := ih (by omega)
    have h0 := (level_bounds hk).1
    have ht : level k - level (k+1) = 1/128 := by
      unfold level
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_succ]
      norm_num
      ring
    have hp : level (k+1) ≤ level k := by linarith
    have hi : radial (level k)*(1/128) ≤ ∫ z in level (k+1)..level k, radial z := by
      rw [intervalIntegral.integral_of_le hp]
      have hle := setIntegral_ge_of_const_le (μ := volume)
        (s := Ioc (level (k+1)) (level k)) (f := radial) (c := radial (level k))
        measurableSet_Ioc (by simp [Real.volume_Ioc])
        (fun z hz => radial_antitone (h0.trans hz.1.le) hz.2) radial_int.integrableOn
      rw [Real.volume_real_Ioc_of_le hp,ht] at hle
      simpa only [smul_eq_mul, mul_comm] using hle
    rw [accum,Nat.cast_add,add_div,
      ←intervalIntegral.integral_add_adjacent_intervals
        (radial_cts.intervalIntegrable (level (k+1)) (level k))
        (radial_cts.intervalIntegrable (level k) 1),mul_add]
    exact add_le_add ((step_lower _).trans (mul_le_mul_of_nonneg_left hi (by positivity))) h

def band (pos : Bool) (k : ℕ) : Set ℝ :=
  if pos then Ioo (level k) 1 else Ioo (-1) (-(level k))

theorem band_m (pos : Bool) (k : ℕ) : MeasurableSet (band pos k) := by
  unfold band
  split <;> exact measurableSet_Ioo

theorem band_bound (pos : Bool) {k : ℕ} (hk : k ≤ 128) :
    (accum k : ℝ)/scale ≤ 2/π * ∫ z in band pos k, radial z := by
  have hl := (level_bounds hk).2
  have he : (∫ z in band pos k, radial z) = ∫ z in level k..1, radial z := by
    cases pos
    · simp only [band,Bool.false_eq_true,if_false]
      rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (neg_le_neg hl)]
      have h := intervalIntegral.integral_comp_sub_left radial (a := level k) (b := 1) 0
      simp only [zero_sub,radial,neg_sq] at h
      exact h.symm
    · simp only [band,if_true]
      rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hl]
  rw [he]
  exact accum_integral k hk

#print axioms band_bound
end MAIS.CoinLine.Mixed.Geometry
