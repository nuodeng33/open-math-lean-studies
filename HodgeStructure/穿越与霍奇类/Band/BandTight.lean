import BandVariance

noncomputable section
open Finset
namespace Band
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem meanBound {p : ι → ℝ} {v : ι → κ → ℝ} {c : ℝ}
    (hp : ∑ i, p i = 1) (hb : ∀ i, 0 ≤ p i)
    (hs : ∃ i j, i ≠ j ∧ 0 < p i ∧ 0 < p j)
    (ha : ∀ i j, 0 < p i → 0 < p j → i ≠ j → c ≤ dot (v i) (v j)) :
    c ≤ square (avg (weights p) v) := by
  have hz := part_pos hb hs
  have h := quantitative hp hb hs ha
  have t := (add_nonneg (mul_nonneg hz.le (square_nn _)) (fluct_nn _ _)).trans h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right t hz)

theorem rigid {p : ι → ℝ} {v : ι → κ → ℝ} {c : ℝ}
    (hp : ∑ i, p i = 1) (hb : ∀ i, 0 ≤ p i)
    (hs : ∃ i j, i ≠ j ∧ 0 < p i ∧ 0 < p j)
    (ha : ∀ i j, 0 < p i → 0 < p j → i ≠ j → c ≤ dot (v i) (v j))
    (he : square (avg (weights p) v) ≤ c) :
    ∀ i, 0 < p i → v i = avg (weights p) v := by
  have hz := part_pos hb hs
  have e := he.antisymm (meanBound hp hb hs ha)
  have h := quantitative hp hb hs ha
  rw [e, sub_self, mul_zero] at h
  have han := mul_nonneg hz.le (square_nn (avg (weights p) v - avg p v))
  have hbn := fluct_nn p v
  have ha0 : (∑ i, part p i) * square (avg (weights p) v - avg p v) = 0 := by linarith
  have hb0 : fluct p v = 0 := by linarith
  have ee := square_zero ((mul_eq_zero.mp ha0).resolve_left hz.ne')
  intro i hi
  rw [ee]
  have H := (sum_eq_zero_iff_of_nonneg (s := univ)
    (f := fun j => p j ^ 2 * square (v j - avg p v))
    (fun _ _ => mul_nonneg (sq_nonneg _) (square_nn _))).mp hb0 i (mem_univ _)
  exact square_zero ((mul_eq_zero.mp H).resolve_left (pow_ne_zero _ hi.ne'))

end Band
