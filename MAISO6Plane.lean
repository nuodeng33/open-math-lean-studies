module

public import MAISO6Pair
@[expose] public section

namespace MAIS.O6
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal
variable {α a b c : ℝ}

def pairCost (α : ℝ) := oneCost α + oneCost α

theorem pairCost_finite (h : α < 1) : pairCost α ≠ ∞ :=
  ENNReal.add_ne_top.mpr ⟨oneCost_finite h,oneCost_finite h⟩

theorem quadratic_moment (ha : 0 < α) (h : a ≠ 0) (b c : ℝ) :
    (∫⁻ x in Icc (0:ℝ) 1, invpow α (a*x^2 + 2*b*x + c)) ≤
      pairCost α * invpow α (√|b^2-a*c|) := by
  obtain ⟨r,s,he⟩ := quadratic_pair h b c
  let d := √|b^2-a*c|
  have hm : Measurable (fun x => invpow α (nearPair r s x)) := by
    apply Continuous.measurable
    apply (invpow_cont α).comp'
    unfold nearPair
    fun_prop
  calc
    _ ≤ ∫⁻ x in Icc (0:ℝ) 1, invpow α d * invpow α (nearPair r s x) := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [←invpow_mul]
      apply invpow_mono ha.le
      rw [abs_of_nonneg (mul_nonneg (sqrt_nonneg _) (nearPair_nn r s x))]
      exact (he x).1
    _ ≤ _ := by
      rw [lintegral_const_mul _ hm,mul_comm]
      gcongr
      exact pair_moment ha _ _

theorem discriminant_moment (ha : 0 < α) (h : a ≠ 0) (b c : ℝ) :
    (∫⁻ x in Icc (0:ℝ) 1, invpow α (√|a*x^2 + 2*b*x + c|)) ≤
      pairCost α * invpow α (√|a|) := by
  obtain ⟨r,s,he⟩ := quadratic_pair h b c
  have hm : Measurable (fun x => invpow α (nearPair r s x)) := by
    apply Continuous.measurable
    apply (invpow_cont α).comp'
    unfold nearPair
    fun_prop
  calc
    _ ≤ ∫⁻ x in Icc (0:ℝ) 1, invpow α (√|a|) * invpow α (nearPair r s x) := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [←invpow_mul]
      apply invpow_mono ha.le
      rw [abs_of_nonneg (mul_nonneg (sqrt_nonneg _) (nearPair_nn r s x)),
        abs_of_nonneg (sqrt_nonneg _),←Real.sqrt_sq (nearPair_nn r s x),
        ←Real.sqrt_mul (abs_nonneg a)]
      exact Real.sqrt_le_sqrt (he x).2
    _ ≤ _ := by
      rw [lintegral_const_mul _ hm,mul_comm]
      gcongr
      exact pair_moment ha _ _

def plane (a b c d e f x y : ℝ) :=
  a*x^2 + 2*(b*y+d)*x + (c*y^2+2*e*y+f)

theorem plane_moment (ha : 0 < α) (ha' : α < 1)
    (h : a ≠ 0) (hg : b^2-a*c ≠ 0) (d e f : ℝ) :
    (∫⁻ y in Icc (0:ℝ) 1, ∫⁻ x in Icc (0:ℝ) 1, invpow α (plane a b c d e f x y)) ≤
      (pairCost α)^2 * invpow α (√|b^2-a*c|) := by
  let K := b^2-a*c
  let B := b*d-a*e
  let C := d^2-a*f
  calc
    _ ≤ ∫⁻ y in Icc (0:ℝ) 1, pairCost α * invpow α (√|K*y^2 + 2*B*y + C|) := by
      apply lintegral_mono
      intro y
      dsimp only
      rw [show K*y^2+2*B*y+C = (b*y+d)^2-a*(c*y^2+2*e*y+f) by unfold K B C; ring]
      exact quadratic_moment ha h _ _
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ (pairCost_finite ha'),sq,mul_assoc]
      exact mul_le_mul_of_nonneg_left (discriminant_moment ha hg B C) bot_le

#print axioms plane_moment
end
end MAIS.O6
