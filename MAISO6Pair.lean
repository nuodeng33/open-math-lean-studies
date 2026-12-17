module

public import MAISO6InvPow
public import Mathlib.Tactic.NthRewrite
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! A uniform two-direction negative moment for arbitrary affine lower
terms, obtained without Fourier inversion or diagonalization. -/
namespace MAIS.O6
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal
variable {α a b c x y : ℝ}

def nearPair (r s x : ℝ) := min |x-r| |x-s|
theorem nearPair_nn (r s x : ℝ) : 0 ≤ nearPair r s x := le_min (abs_nonneg _) (abs_nonneg _)

theorem pair_moment (ha : 0 < α) (r s : ℝ) :
    (∫⁻ x in Icc (0:ℝ) 1, invpow α (nearPair r s x)) ≤ oneCost α + oneCost α := by
  calc
    _ ≤ ∫⁻ x in Icc (0:ℝ) 1, invpow α (x-r) + invpow α (x-s) := by
      apply lintegral_mono
      intro x
      dsimp only [nearPair]
      rcases le_total |x-r| |x-s| with h|h
      · rw [min_eq_left h];simpa only [invpow,abs_abs] using
          (le_add_right (le_refl (invpow α (x-r))) : invpow α (x-r) ≤ _ + invpow α (x-s))
      · rw [min_eq_right h];simpa only [invpow,abs_abs] using
          (le_add_left (le_refl (invpow α (x-s))) : invpow α (x-s) ≤ invpow α (x-r) + _)
    _ ≤ _ := by
      have hm : Measurable (fun x => invpow α (x-r)) :=
        ((invpow_cont α).comp (continuous_id.sub continuous_const)).measurable
      rw [lintegral_add_left hm]
      exact add_le_add (shift_moment ha _) (shift_moment ha _)

private theorem abs_gap (z d : ℝ) :
    abs (|z| - √|d|) * (|z| + √|d|) ≤ |z^2 - d| := by
  have hz : 0 ≤ |z| + √|d| := by positivity
  nth_rw 1 [← abs_of_nonneg hz]
  rw [←abs_mul,mul_comm,←sq_sub_sq,sq_abs,Real.sq_sqrt (abs_nonneg _)]
  rcases le_total 0 d with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,abs_of_nonneg (sub_nonneg.mpr (h.trans (sq_nonneg z))),abs_le]
    constructor <;> linarith [sq_nonneg z]

theorem quadratic_pair (ha : a ≠ 0) (b c : ℝ) :
    ∃ r s, ∀ x, (√|b^2-a*c|) * nearPair r s x ≤ |a*x^2+2*b*x+c| ∧
      |a| * (nearPair r s x)^2 ≤ |a*x^2+2*b*x+c| := by
  let d := b^2-a*c
  let u := √|d|
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  let r := (u-b)/a
  let s := (-u-b)/a
  refine ⟨r,s,fun x => ?_⟩
  let z := a*x+b
  let n := nearPair r s x
  have hn := nearPair_nn r s x
  have hx : |a| * n ≤ abs (|z|-u) := by
    rcases le_total 0 z with h|h
    · rw [abs_of_nonneg h]
      refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _)).trans_eq ?_
      rw [←abs_mul]
      congr 1
      unfold r z
      field_simp
      ring
    · rw [abs_of_nonpos h,←abs_neg (-z-u)]
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)).trans_eq ?_
      rw [←abs_mul]
      congr 1
      unfold s z
      field_simp
      ring
  have hq : (|a| *n) * (|z|+u) ≤ |a| * |a*x^2+2*b*x+c| := by
    refine (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ |z|+u)).trans
      ((abs_gap z d).trans_eq ?_)
    rw [←abs_mul]
    congr 1
    unfold z d
    ring
  have h₁ : u ≤ |z|+u := le_add_of_nonneg_left (abs_nonneg _)
  have h₂ : |a| *n ≤ |z|+u := hx.trans (by rw [abs_le];constructor <;> linarith [abs_nonneg z])
  constructor
  · apply le_of_mul_le_mul_left _ (abs_pos.mpr ha)
    exact le_trans (by change |a| *(u*n) ≤ (|a| *n)*u;exact le_of_eq (by ring))
      ((mul_le_mul_of_nonneg_left h₁ (mul_nonneg (abs_nonneg _) hn)).trans hq)
  · apply le_of_mul_le_mul_left _ (abs_pos.mpr ha)
    exact le_trans (by change |a| *(|a| *n^2) ≤ (|a| *n)*(|a| *n);exact le_of_eq (by ring))
      ((mul_le_mul_of_nonneg_left h₂ (mul_nonneg (abs_nonneg _) hn)).trans hq)

#print axioms quadratic_pair
end
end MAIS.O6
