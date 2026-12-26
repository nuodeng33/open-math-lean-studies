module

public import RankCompetition.NR01.TransferBranch
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Exact formulas and two bounds for the contribution of a single
interval. The mean value theorem will also give a lower bound at the
opposite profile. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset

namespace RankCompetition.NR01.Transfer

def rad (d t : ℝ) := √(t^2+d^2)

lemma rad_pos (d : ℝ) {t : ℝ} (ht : 0 < t) : 0 < rad d t := by
  unfold rad
  positivity

lemma rad_sq (d t : ℝ) : (rad d t)^2 = t^2+d^2 := Real.sq_sqrt (by positivity)

lemma rad_le {d e t : ℝ} (h : |d| ≤ |e|) : rad d t ≤ rad e t := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, sq_abs] at hh
  exact Real.sqrt_le_sqrt (add_le_add_right hh _)

lemma le_rad (d t : ℝ) : |d| ≤ rad d t := by
  unfold rad
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg t))

lemma t_le_rad (d t : ℝ) : t ≤ rad d t := by
  refine (le_abs_self t).trans ?_
  unfold rad
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg d))

lemma rad_eq (d : ℝ) {t : ℝ} (ht : 0 < t) :
    √(1+(d/t)^2) = rad d t / t := by
  rw [show 1+(d/t)^2 = (t^2+d^2) / t^2 by field_simp,
      Real.sqrt_div (by positivity), Real.sqrt_sq ht.le]
  rfl

lemma arc_eq (d : ℝ) {t : ℝ} (ht : 0 < t) :
    arc (d/t) = d/(2*rad d t) := by
  unfold arc
  rw [rad_eq _ ht]
  field_simp

lemma arcA_eq (d : ℝ) {t : ℝ} (ht : 0 < t) :
    arcA (d/t) = t^3/(2*(rad d t)^3) := by
  have hr := rad_pos d ht
  unfold arcA
  rw [rad_eq _ ht,show 1+(d/t)^2 = (rad d t)^2 / t^2 by rw [rad_sq]; field_simp]
  field_simp

lemma arcB_eq (d : ℝ) {t : ℝ} (ht : 0 < t) :
    arcB (d/t) = -3*d*t^4/(2*(rad d t)^5) := by
  have hr := rad_pos d ht
  unfold arcB
  rw [rad_eq _ ht,show 1+(d/t)^2 = (rad d t)^2 / t^2 by rw [rad_sq]; field_simp]
  field_simp

lemma arc_neg (x : ℝ) : arc (-x) = -arc x := by
  simp [arc, neg_div]

lemma arc_upper (d : ℝ) {t : ℝ} (ht : 0 < t) : arc (d/t) ≤ 1/2 := by
  have hd := (le_abs_self d).trans (le_rad d t)
  have h := rad_pos d ht
  rw [arc_eq _ ht]
  field_simp
  exact hd

lemma arc_tail {d t : ℝ} (ht : 0 < t) (hd : 0 ≤ d) :
    1/2 - arc (d/t) ≤ t^2/(t^2+d^2) := by
  have hr := rad_pos d ht
  have hg : d ≤ rad d t := (le_abs_self d).trans (le_rad d t)
  rw [arc_eq _ ht, ← rad_sq]
  field_simp
  nlinarith [rad_sq d t, mul_nonneg hd (sub_nonneg.mpr hg)]

variable {z : Pt} {a : ℝ}

lemma beam_le (c : ℝ) (ha : 0 < a) (ht : 0 < z.2) :
    a * (beam c).F z ≤ branch c a z := by
  have h₁ := arc_upper (z.1 - left c) ht
  have h₂ := arc_upper (-(z.1 - right c)) ht
  rw [neg_div,arc_neg] at h₂
  unfold branch
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ ha.le
  change arc ((z.1-left c)/z.2) - arc ((z.1-right c)/z.2) ≤ _
  rcases le_total z.1 (left c) with hl | hl
  · rw [delta_left hl]
    have e := arc_tail ht (neg_nonneg.mpr (sub_nonpos.mpr hl))
    rw [neg_div,arc_neg,neg_sq] at e
    linarith
  rcases le_total (right c) z.1 with hr | hr
  · rw [delta_right hr]
    linarith [arc_tail ht (sub_nonneg.mpr hr)]
  rw [delta_mid hl hr, zero_pow (by decide : 2 ≠ 0), add_zero, div_self (by positivity)]
  linarith

lemma beam_eval (c : ℝ) (ht : 0 < z.2) :
    ∃ y ∈ Set.Ioo (left c) (right c),
      (beam c).F z = z.2^2 / (2 * (rad (z.1-y) z.2)^3) := by
  let f := fun y : ℝ => arc ((y-z.1)/z.2)
  let g := fun y : ℝ => z.2^2 / (2*(rad (z.1-y) z.2)^3)
  have hd (y) : HasDerivAt f (g y) y := by
    have h := (arc_d _).comp y (((hasDerivAt_id' y).sub_const z.1).div_const z.2)
    convert h using 1
    · rfl
    unfold g
    rw [arcA_eq _ ht, show rad (y-z.1) z.2 = rad (z.1-y) z.2 by unfold rad; rw [sub_sq_comm]]
    field_simp
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope f g (left_lt_right c)
    (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => hd y)
  refine ⟨y,hy,?_⟩
  have h₀ : right c - left c = 1 := by unfold right left; ring
  rw [h₀,div_one] at he
  change arc ((z.1-left c)/z.2) - arc ((z.1-right c)/z.2) = g y
  rw [he]
  unfold f
  rw [← neg_sub z.1 (right c), ← neg_sub z.1 (left c), neg_div, neg_div, arc_neg, arc_neg]
  ring

lemma delta_le {c x y : ℝ} (hy : y ∈ Set.Ioo (left c) (right c)) :
    |delta c x| ≤ |x-y| := by
  rcases le_total x (left c) with h | h
  · rw [delta_left h,abs_of_nonpos (sub_nonpos.mpr h)]
    exact le_trans (by linarith [hy.1] : -(x-left c) ≤ -(x-y)) (neg_le_abs _)
  rcases le_total (right c) x with k | k
  · rw [delta_right k, abs_of_nonneg (sub_nonneg.mpr k)]
    exact le_trans (by linarith [hy.2] : x-right c ≤ x-y) (le_abs_self _)
  rw [delta_mid h k, abs_zero]
  exact abs_nonneg _

lemma beam_far (c : ℝ) (ha : 0 < a) (ht : 0 < z.2) {R : ℝ}
    (hR : R ≤ 2 * rad (delta c z.1) z.2) :
    a * (beam c).F z * R ≤ branch c a z := by
  obtain ⟨y,hy,he⟩ := beam_eval c ht
  have hd := rad_pos (delta c z.1) ht
  have hd' := rad_pos (z.1-y) ht
  have hle := rad_le (t := z.2) (delta_le (x := z.1) hy)
  calc
    _ ≤ a * (beam c).F z * (2 * rad (delta c z.1) z.2) :=
      mul_le_mul_of_nonneg_left hR (mul_pos ha (beam_solves c ht).pos).le
    _ ≤ _ := by
      unfold branch
      rw [he,← rad_sq]
      field_simp
      exact pow_le_pow_left₀ hd.le hle 3

end RankCompetition.NR01.Transfer
