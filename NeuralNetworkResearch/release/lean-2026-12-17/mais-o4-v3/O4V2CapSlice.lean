import MAISO4Competitor
import MAISO4Packing
import MAISO4Coercive

/-! # The planar first-cap slice of the O4 v2 numerical example

This file works with the original clipped tied model. No restriction to
symmetric lengths, biases, or signs is made in the competitor comparison.
The sole outstanding analytic input is displayed as `RowBound`.
-/

open MeasureTheory Set
open scoped BigOperators Classical
namespace MAIS.O4.V2.Slice
noncomputable section
open SparseUniform O4FirstCap O4RowEfficiency Rank Endpoint

private theorem floor_small {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 2/5) (z : ℝ) :
    1/43 ≤ R (1/4) a z := by
  by_cases hb : z ≤ 0
  · have h : (1-a)^2 / 3 ≤ U a z := by
      have hh : (1-a)^2 / 3 = ∫ x, (1-a)^2 * x^2 ∂coordinateLaw 0 := by
        rw [integral_const_mul, Upow]
        norm_num
        ring
      rw [hh]
      apply integral_mono_ae (coordinate_integrable 0 (by fun_prop))
        (coordinate_integrable 0 (by unfold relu; fun_prop))
      filter_upwards [coordinateLaw_ae_unit 0] with x hx
      have hy : relu (a*x+z) ≤ a*x := max_le (mul_nonneg ha hx.1) (by linarith)
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (by linarith) hx.1) (by linarith) _
    rw [R]
    nlinarith only [h, sq_nonneg (relu z),
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/5) (show 3/5 ≤ 1-a by linarith) 2]
  · have hz := le_of_not_ge hb
    have h : U a z = (a-1)^2/3 + (a-1)*z + z^2 := by
      have hh : U a z = ∫ x, (a-1)^2*x^2 + (2*(a-1)*z)*x^1 + z^2 ∂coordinateLaw 0 := by
        apply integral_congr_ae
        filter_upwards [coordinateLaw_ae_unit 0] with x hx
        rw [relu,max_eq_right (add_nonneg (mul_nonneg ha hx.1) hz)]
        ring
      letI := coordinateLaw_probability (s:=0) le_rfl zero_le_one
      rw [hh, integral_add (coordinate_integrable _ (by fun_prop)) (integrable_const _),
        integral_add (coordinate_integrable _ (by fun_prop)) (coordinate_integrable _ (by fun_prop)),
        integral_const_mul, integral_const_mul, Upow, Upow, integral_const]
      norm_num
      ring
    rw [R,relu,max_eq_right hz,h]
    nlinarith only [sq_nonneg (z+(a-1)/8),
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/5) (show 3/5 ≤ 1-a by linarith) 2]

private theorem floor_large {a : ℝ} (ha : 33/10 ≤ a) (z : ℝ) :
    1/43 ≤ R (1/4) a z := by
  rw [← R_eq (by norm_num) (by norm_num)]
  apply le_trans _ (mix_floor (by norm_num) (by norm_num) (by linarith) z)
  have hp : 0 < a+1 := by linarith
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  nlinarith only [ha,sq_nonneg (a-33/10)]

private theorem preserve {a g h b t : ℝ} (hb : ∀ z, t ≤ R (1/4) a z) :
    t ≤ L (1/4) a g h b := by
  letI := coordinateLaw_probability (s:=1-1/4) (by norm_num) (by norm_num)
  have ht : t = ∫ _ : ℝ, t ∂coordinateLaw (1-1/4) := by rw [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  refine ht.trans_le (integral_mono (integrable_const t)
    (coordinate_integrable _ (by fun_prop)) fun z => ?_)
  refine ht.trans_le (integral_mono (integrable_const t)
    (coordinate_integrable _ (by fun_prop)) fun y => ?_)
  exact hb _

/-- Uniform cut for every competitor capable of beating the 1/43 threshold.
This excludes *all* dropped columns and bounds both extreme length ratios. -/
theorem diag_bounds {W : W3} {d : X3} (hc : tiedRisk (1-1/4) W d < 1/43) (i : Fin 3) :
    2/5 < G W i i ∧ G W i i < 33/10 := by
  have hl : row (1-1/4) W d i < 1/43 := lt_of_le_of_lt
    (Finset.single_le_sum (fun j _ => row_nonneg W d j) (Finset.mem_univ i)) hc
  obtain ⟨j,k,hij,hik,hjk⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    fin_cases i
    · exact ⟨1,2,by decide⟩
    · exact ⟨0,2,by decide⟩
    · exact ⟨0,1,by decide⟩
  rw [row_L (by norm_num) (by norm_num) W d i j k hij hik hjk] at hl
  exact ⟨lt_of_not_ge fun h => hl.not_ge (preserve (floor_small (G_nonneg W i) h)),
         lt_of_not_ge fun h => hl.not_ge (preserve (floor_large h))⟩

#print axioms diag_bounds

/-- Every competitor passing the risk cut lies on a saturated absolute Gram face.
Positive cross signs remain allowed, and no equality of the lengths is used. -/
theorem saturated {W : W3} (hc : gramCap W (1/2)) (hp : ∀ i, 0 < G W i i)
    (i j : Fin 3) (hij : i ≠ j) :
    4 * (G W i j)^2 = G W i i * G W j j := by
  let len := fun k => Real.sqrt (G W k k)
  let V : W3 := fun r k => W r k / len k
  have hx (k : Fin 3) : 0 < len k := Real.sqrt_pos.mpr (hp k)
  have hb (k : Fin 3) : len k ^ 2 = G W k k := Real.sq_sqrt (hp k).le
  have hG (k l : Fin 3) : G V k l = G W k l / (len k * len l) := by
    change (∑ r, (W r k / len k) * (W r l / len l)) = (∑ r, W r k * W r l) / _
    simp_rw [div_mul_div_comm, div_eq_mul_inv, ← Finset.sum_mul]
  have hd (k : Fin 3) : G V k k = 1 := by
    rw [hG,← sq,hb,div_self (hp k).ne']
  have hr : (G V).rank ≤ 2 :=
    (Matrix.rank_mul_le_right _ _).trans (by simpa using V.rank_le_card_height)
  have hu (k l : Fin 3) (hkl : k ≠ l) : |G V k l| ≤ 1/(↑(2:ℕ):ℝ) := by
    have he : 0 < len k * len l := mul_pos (hx _) (hx _)
    rw [hG,abs_div,abs_of_pos he,div_le_iff₀ he]
    simpa [G,len,mul_assoc] using hc k l hkl
  have hs := first_cap_forces_offdiag (n:=2) (by decide) (G V) hr hd hu i j hij
  rw [hG,abs_div,abs_of_pos (mul_pos (hx i) (hx j)),
    div_eq_iff (mul_pos (hx i) (hx j)).ne'] at hs
  have hh := congrArg (fun x : ℝ => x^2) hs
  simp only [sq_abs,mul_pow,hb] at hh
  norm_num at hh
  linarith

def pot (t : ℝ) := (4*t^2-1)/(4*t^2+1)

theorem ratio {a d g : ℝ} (ha : 2/5 < a ∧ a < 33/10)
    (hd : 2/5 < d ∧ d < 33/10) (he : 4*g^2 = a*d) :
    |g/a| ∈ Icc (17/100:ℝ) (29/20) ∧ pot (g/a) = (d-a)/(d+a) := by
  have hp : 0 < a := by linarith [ha.1]
  have hq : 0 < d := by linarith [hd.1]
  have hs : 4*(g/a)^2 = d/a := by
    field_simp
    linarith only [he]
  have h1 : (17/100:ℝ)^2 ≤ |g/a|^2 := by
    rw [sq_abs]
    have hf : (4:ℝ)* (17/100)^2 ≤ d/a := (le_div_iff₀ hp).mpr (by linarith [ha.2,hd.1])
    linarith
  have h2 : |g/a|^2 ≤ (29/20:ℝ)^2 := by
    rw [sq_abs]
    have hf : d/a ≤ (4:ℝ)*(29/20)^2 := (div_le_iff₀ hp).mpr (by linarith [ha.1,hd.2])
    linarith
  refine ⟨⟨?_,?_⟩,?_⟩
  · nlinarith only [h1,abs_nonneg (g/a)]
  · nlinarith only [h2]
  · unfold pot
    rw [hs]
    field_simp

/-- Residual, scalar comparison. The two signs may each be arbitrary.
    The relaxation covers every amplitude, including unequal tied lengths. -/
def RowBound (A κ : ℝ) : Prop :=
  ∀ (u v z a : ℝ), |u| ∈ Icc (17/100:ℝ) (29/20) →
    |v| ∈ Icc (17/100:ℝ) (29/20) → 2/5 < a → a < 33/10 →
    1/12 - (A + κ * (pot u + pot v)) ≤ L (1/4) a (a*u) (a*v) (a*z)

theorem comparison {A κ : ℝ} (hc : 1/4 - 3*A ≤ 1/43) (hrow : RowBound A κ)
    (W : W3) (b : X3) (hcap : gramCap W (1/2)) :
    1/4 - 3*A ≤ tiedRisk (1-1/4) W b := by
  by_cases hl : 1/43 ≤ tiedRisk (1-1/4) W b
  · exact hc.trans hl
  have hd := diag_bounds (lt_of_not_ge hl)
  have hp (i : Fin 3) : 0 < G W i i := by linarith [(hd i).1]
  let r (i j : Fin 3) := (G W j j - G W i i) / (G W j j + G W i i)
  have hr (i j : Fin 3) : r i j = -r j i := by
    unfold r
    rw [add_comm (G W j j),← neg_div,neg_sub]
  have pay (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      1/12 - (A + κ * (r i j + r i k)) ≤ row (1-1/4) W b i := by
    obtain ⟨hj,ej⟩ := ratio (hd i) (hd j) (saturated hcap hp i j hij)
    obtain ⟨hk,ek⟩ := ratio (hd i) (hd k) (saturated hcap hp i k hik)
    have h := hrow _ _ (b i / G W i i) _ hj hk (hd i).1 (hd i).2
    rw [ej,ek,mul_div_cancel₀ _ (hp i).ne',mul_div_cancel₀ _ (hp i).ne',
      mul_div_cancel₀ _ (hp i).ne'] at h
    rw [row_L (by norm_num) (by norm_num) W b i j k hij hik hjk]
    exact h
  have h0 := pay 0 1 2 (by decide) (by decide) (by decide)
  have h1 := pay 1 0 2 (by decide) (by decide) (by decide)
  have h2 := pay 2 0 1 (by decide) (by decide) (by decide)
  rw [hr 1 0] at h1
  rw [hr 2 0, hr 2 1] at h2
  rw [tied_total,Fin.sum_univ_three]
  linarith only [h0,h1,h2]

/-- Actual trial in the two-dimensional model; not just an abstract Gram matrix. -/
theorem trial_upper {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    P (1/4) (1/2) ≤ 3 * L (1/4) a (-a/2) (-a/2) (a*b) := by
  have he := competitor (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) ha ha
    (by norm_num : (0:ℝ) ≤ 1/2) le_rfl (a*b) (a*b)
  have hn : nose a a (1/2) = -a/2 := by
    unfold nose
    linarith only [Real.mul_self_sqrt ha]
  rw [show (1:ℝ)-2*(1/2)^2 = 1/2 by norm_num,hn,show -a*(1/2) = -a/2 by ring] at he
  linarith only [he]

#print axioms saturated
#print axioms ratio
#print axioms comparison
#print axioms trial_upper
end
end MAIS.O4.V2.Slice

