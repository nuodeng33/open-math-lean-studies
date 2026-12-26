module

public import RankCompetition.NR01.ShadowClosure
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The short angular equation from two side tangents
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Real

def gap (t a b : ℝ) : ℝ := sin a * sin b - sin t * sin (a+b+3*t)

theorem gap_comm (t a b : ℝ) : gap t a b = gap t b a := by
  rw [gap,gap,add_comm a b,mul_comm (sin a)]

private theorem gap_mono {t a b c : ℝ} (hp : 0 < t) (ha : 0 ≤ a)
    (hc : c ≤ π/2) (hac : a ≤ c) (hlo : t ≤ b) (hb : b ≤ π/2)
    (hi : c+b+3*t ≤ π) : gap t a b ≤ gap t c b := by
  have hd := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ (c-a)/2 by linarith)
    (by linarith)
  have hs := sin_le_sin_of_le_of_le_pi_div_two (by linarith : -(π/2) ≤ t) hb hlo
  have ht := sin_nonneg_of_nonneg_of_le_pi hp.le (by linarith)
  have hc' := cos_nonneg_of_mem_Icc
    (show (c+a)/2 ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith,by linarith⟩)
  have hl := cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ (c+a)/2 by linarith)
    (show (c+a)/2 + b + 3*t ≤ π by linarith) (by linarith)
  have he : 0 ≤ 2*sin ((c-a)/2) *
      (cos ((c+a)/2) * sin b - sin t * cos ((c+a)/2+b+3*t)) := by
    apply mul_nonneg (by positivity)
    apply sub_nonneg.mpr
    rw [mul_comm (sin t)]
    exact (mul_le_mul_of_nonneg_right hl ht).trans (mul_le_mul_of_nonneg_left hs hc')
  have h₁ := sin_sub_sin c a
  have h₂ := sin_sub_sin (c+b+3*t) (a+b+3*t)
  rw [show c+b+3*t-(a+b+3*t) = c-a by ring,
    show (c+b+3*t+(a+b+3*t))/2 = (c+a)/2+b+3*t by ring] at h₂
  unfold gap
  linear_combination he - sin b * h₁ + sin t * h₂

private theorem gap_two (t : ℝ) (hp : 0 < t) (h : 10*t < π) :
    0 < gap t (2*t) (5*t) := by
  have he : gap t (2*t) (5*t) = 2*sin t * sin (5*t) * (cos t - cos (5*t)) := by
    rw [gap,show 2*t+5*t+3*t = 2*(5*t) by ring,sin_two_mul,sin_two_mul]
    ring
  rw [he]
  have h1 := sin_pos_of_pos_of_lt_pi hp (by linarith)
  have h2 := sin_pos_of_pos_of_lt_pi (show 0 < 5*t by linarith) (by linarith)
  have h3 := cos_lt_cos_of_nonneg_of_le_pi hp.le (show 5*t ≤ π by linarith) (by linarith)
  exact mul_pos (by positivity) (sub_pos.mpr h3)

private theorem gap_three (t : ℝ) (hp : 0 < t) (h : 9*t < π) :
    0 < gap t (3*t) (3*t) := by
  have he : gap t (3*t) (3*t) = 4*sin t * sin (3*t) * (sin (3*t)^2 - sin t^2) := by
    rw [gap,show 3*t+3*t+3*t = 3*(3*t) by ring,sin_three_mul (3*t)]
    linear_combination sin (3*t) * sin_three_mul t
  rw [he]
  have h1 := sin_pos_of_pos_of_lt_pi hp (by linarith)
  have h2 := sin_pos_of_pos_of_lt_pi (show 0 < 3*t by linarith) (by linarith)
  have h3 := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith : -(π/2) ≤ t)
    (show 3*t ≤ π/2 by linarith) (by linarith)
  exact mul_pos (by positivity) (sub_pos.mpr (sq_lt_sq' (by linarith) h3))

private theorem gap_four (t : ℝ) (hp : 0 < t) (h : t ≤ 9/100) :
    gap t (2*t) (4*t) < 0 := by
  have h₁ := sin_gt_sub_cube (show 0 < 9*t by linarith)
  have hc : (9*t)^3 / 6 < t := by
    have := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hp.le h 2) hp.le
    nlinarith
  have ht := sin_pos_of_pos_of_lt_pi hp (by linarith [pi_gt_three])
  have h₂ := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ 4*t by linarith) (by linarith [pi_gt_three])
  have he : 2 * cos t * sin (4*t) < sin (9*t) := by
    have := mul_le_mul_of_nonneg_right (cos_le_one t) h₂
    linarith [sin_le (show 0 ≤ 4*t by linarith)]
  rw [gap,show 2*t+4*t+3*t = 9*t by ring,sin_two_mul]
  linear_combination sin t * he

private theorem gap_positive {t a b : ℝ} (hp : 0 < t) (hlo : 35*t ≤ π)
    (ha : 2*t ≤ a)
    (h1 : a ≤ π/2) (h2 : b ≤ π/2) (h3 : a+b+3*t ≤ π)
    (h4 : a ≤ b) (h5 : 3*t ≤ a ∨ 5*t ≤ b) : 0 < gap t a b := by
  rcases h5 with h5|h5
  · have hu := (gap_three t hp (by linarith)).trans_le
      (gap_mono hp (by linarith) h1 h5 (by linarith) (by linarith) (by linarith))
    rw [gap_comm t a (3*t)] at hu
    rw [gap_comm]
    exact hu.trans_le (gap_mono hp (by linarith) h2 (by linarith) (by linarith)
      h1 (by linarith))
  have hu := (gap_two t hp (by linarith)).trans_le
    (gap_mono hp (by linarith) h1 ha (by linarith) (by linarith) (by linarith))
  rw [gap_comm t a (5*t)] at hu
  rw [gap_comm]
  exact hu.trans_le (gap_mono hp (by linarith) h2 h5 (by linarith) h1 (by linarith))

private theorem integral_pair {a b : ℕ} (hn : 35 ≤ n) (ha : 2 ≤ a) (hab : a ≤ b)
    (h1 : 2*b ≤ n) (h3 : a+b+3 ≤ n) :
    gap (theta n) ((a:ℝ)*theta n) ((b:ℝ)*theta n) ≠ 0 := by
  let t := theta n
  have hp : 0 < t := positive_step (by omega)
  have hpi : (n:ℝ)*t = π := full_turn (by omega)
  have hle {i j : ℕ} (he : i ≤ j) : (i:ℝ)*t ≤ j*t :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast he) hp.le
  have hs : 35*t ≤ π := by
    have he := hle hn
    norm_num at he
    linarith
  have ht : 2*t ≤ a*t := by simpa using hle ha
  have ht' := hle hab
  have hb : (b:ℝ)*t ≤ π/2 := by
    have he := hle h1
    push_cast at he
    linarith
  have hsum : (a:ℝ)*t+b*t+3*t ≤ π := by
    have he := hle h3
    push_cast at he
    linarith
  change gap t _ _ ≠ 0
  by_cases h : 3 ≤ a ∨ 5 ≤ b
  · have h5 : 3*t ≤ a*t ∨ 5*t ≤ b*t := by
      rcases h with h|h
      · left;simpa using hle h
      right;simpa using hle h
    exact (gap_positive hp hs ht (by linarith) hb hsum ht' h5).ne'
  have he : a = 2 := by omega
  subst a
  have hlu := hle (show b ≤ 4 by omega)
  norm_num at hlu
  have hgap := gap_four t hp (by linarith [pi_lt_d2])
  norm_num
  rw [gap_comm t (2*t) (b*t)]
  rw [gap_comm] at hgap
  exact (lt_of_le_of_lt (gap_mono hp (by linarith) (by linarith) hlu (by linarith)
    (by linarith) (by linarith)) hgap).ne

theorem no_long_pair {m q : ℕ} (hn : 35 ≤ n) (hm : 4 ≤ m)
    (h2 : 2*m < n) (hq : 2 ≤ q) (h3 : m+q < n) :
    gap (theta n) (((m-2:ℕ):ℝ)*theta n) (((q-1:ℕ):ℝ)*theta n) ≠ 0 := by
  let t := theta n
  let A := ((m-2 : ℕ):ℝ) * t
  let B := ((q-1 : ℕ):ℝ) * t
  have hp : 0 < t := positive_step (by omega)
  have hpi : (n:ℝ)*t = π := full_turn (by omega)
  have hle {i j : ℕ} (he : i < j) : (i:ℝ)*t < j*t :=
    mul_lt_mul_of_pos_right (by exact_mod_cast he) hp
  have hA : t < A := by simpa [A] using hle (show 1 < m-2 by omega)
  have hB : 2*A+4*t < π := by
    have he := hle (show 2*(m-2)+4 < n by omega)
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat] at he
    unfold A
    linarith
  have hC : A+B+3*t < π := by
    have he := hle (show (m-2)+(q-1)+3 < n by omega)
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_ofNat] at he
    unfold A B
    linarith
  change gap t A B ≠ 0
  by_cases he : q = 2
  · have hb : B = t := by simp [B,he]
    rw [hb,gap]
    have hsn : sin A < sin (A+t+3*t) := by
      rw [← sub_pos,sin_sub_sin]
      have hs := sin_pos_of_pos_of_lt_pi (show 0 < (A+t+3*t-A)/2 by linarith) (by linarith)
      have hc := cos_pos_of_mem_Ioo
        (show (A+t+3*t+A)/2 ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith,by linarith⟩)
      positivity
    rw [mul_comm (sin A)]
    exact sub_ne_zero.mpr (mul_lt_mul_of_pos_left hsn (Gon.sin_pos (by omega : 3 ≤ n))).ne
  by_cases hh : 2*(q-1) ≤ n
  · rcases le_total (m-2) (q-1) with h|h
    · exact integral_pair hn (by omega) h hh (by omega)
    rw [gap_comm]
    exact integral_pair hn (by omega) h (by omega) (by omega)
  have hB' : π < 2*B := by
    have h' := hle (show n < 2*(q-1) by omega)
    rw [Nat.cast_mul,Nat.cast_ofNat] at h'
    unfold B
    linarith
  have hsa := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith : -(π/2) ≤ t)
    (show A ≤ π/2 by linarith) hA
  have hsb := sin_pos_of_pos_of_lt_pi (show 0 < B by linarith) (by linarith)
  have he' : sin (A+B+3*t) ≤ sin B := by
    rw [← sin_pi_sub (A+B+3*t),← sin_pi_sub B]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  exact sub_ne_zero.mpr (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left he' (Gon.sin_pos (by omega : 3 ≤ n)).le)
    (mul_lt_mul_of_pos_right hsa hsb)).ne'

end RankCompetition.NR01.Odd.Cubic
