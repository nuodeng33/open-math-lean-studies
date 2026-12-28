module

public import LogRank.SquareDeepTail

/-! The read grade alone controls the discarded coefficients. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression
open scoped Classical

variable {Z : Type} [Fintype Z] {d k : ℕ} {r a ε : ℝ} {f : Key Z d → ℝ}

theorem grade_concat (r : ℝ) (f g : Key Z d → ℝ) :
    dilate r (concat f g) = concat (dilate r f) (dilate r g) := by
  funext w
  simp only [dilate,concat,mulVec,dotProduct,mul_sum]
  refine sum_congr rfl ?_
  rintro ⟨u,v⟩ _
  by_cases he : w.val = u.val ++ v.val
  · have hl : w.val.length = u.val.length + v.val.length := by
      rw [he,List.length_append]
    rw [hl,pow_add]
    simp only [Moment.tens,dilate]
    ring
  rw [merge_zero _ _ _ he,zero_mul,mul_zero,zero_mul]

theorem grade_split (r a : ℝ) (k : ℕ) (f : Key Z d → ℝ) :
    dilate r (concat f f + a • f - concat (lowBand k f) (lowBand k f)) =
      concat (dilate r (above k f)) (dilate r f) +
      concat (dilate r (lowBand k f)) (dilate r (above k f)) + a • dilate r f := by
  have hl (p q g : Key Z d → ℝ) :
      dilate r (p + a • g - q) = dilate r p + a • dilate r g - dilate r q := by
    funext i
    simp only [dilate,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [hl,grade_concat,grade_concat,add_sub_right_comm]
  congr 1
  unfold concat
  rw [← mulVec_sub,← mulVec_add]
  congr 1
  funext ab
  simp only [Moment.tens,dilate,lowBand,Pi.sub_apply,Pi.add_apply]
  ring

theorem grade_residual (hf : en (dilate r f) ≤ 1)
    (ht : en (dilate r (above k f)) ≤ ε^2) (ha : |a| ≤ ε) :
    en (dilate r (concat f f + a • f - concat (lowBand k f) (lowBand k f))) ≤
      10 * ((d:ℝ)+1) * ε^2 := by
  have hh := (lowBand_grade k f r).trans hf
  have h₁ := (concat_cost (dilate r (above k f)) (dilate r f)).trans
    (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (en_nn _) hf).trans ht)
      (by positivity))
  have h₂ := (concat_cost (dilate r (lowBand k f)) (dilate r (above k f))).trans
    (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (en_nn _) hh).trans ht)
      (by positivity))
  have h₃ : en (a • dilate r f) ≤ ε^2 := by
    rw [en_factor]
    exact (mul_le_of_le_one_right (sq_nonneg _) hf).trans
      (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2)
  rw [grade_split]
  apply (en_add _ _).trans
  have hc := (en_add _ _).trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (by norm_num : (0:ℝ) ≤ 2))
  linarith only [hc,h₃,mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sq_nonneg ε)]

theorem deep_read_error {H : Op Z d} (hh : Moment.Contractive H)
    (p q : Key Z d → ℝ) (n : ℕ) :
    en (read H q n - read H p n) ≤ en (dilate n (q-p)) := by
  have he : read H q n - read H p n = read H (q-p) n := by
    funext y
    simp only [read,Pi.sub_apply,sub_dotProduct]
  rw [he]
  exact read_grade hh _ _

end LogRank.Square
