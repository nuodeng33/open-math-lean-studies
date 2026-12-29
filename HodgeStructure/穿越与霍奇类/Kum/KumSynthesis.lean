import KumLength
namespace KumData.Orbit
open Finset
noncomputable section

def control (i j : Pt) (b c d : ℝ) :=
    b/16 + c/16*(4*(block i j:ℝ)-1) + d/4*(4*(if i=j then 1 else 0) - (block i j:ℝ))

theorem totalCast (t : Lab → ℤ) : ((total t : ℤ) : ℝ) = ∑ i, (t i : ℝ) := by
  simp only [total, viaSum, Int.cast_sum]

theorem pairCast (t : Lab → Vec) (i j : Pt) :
    ((comb t i j : ℤ) : ℝ) = ∑ l, (t l i:ℝ)*sRow l j := by
  simp only [comb,totalCast,Int.cast_mul]

theorem assemble (i j : Pt) (b c d : ℝ) :
    (∑ l, dual l b c d i * ((sRow l j:ℝ) / 5)) = 48 * control i j b c d := by
  have lo := congrArg (Int.cast (R := ℝ)) (lowSum j)
  have mi := congrArg (Int.cast (R := ℝ)) (medSum i j)
  have hi := congrArg (Int.cast (R := ℝ)) (fineSum i j)
  simp only [totalCast, pairCast, Int.cast_mul, Int.cast_ofNat, Int.cast_sub,
    Int.cast_one, Int.cast_ite, Int.cast_zero] at lo mi hi
  have sd (f : Lab → ℝ) : (∑ l, f l / 5) = (∑ l, f l) / 5 := by
    simp only [div_eq_mul_inv, sum_mul]
  simp only [dual, ← mul_div_assoc, sd, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  rw [lo, mi, hi]
  unfold control
  ring

theorem first (a : ℝ) : (∑ _l : Lab, 5*a/3*(3/5)) = 48*a := by
  simp [Lab]
  ring

end
end KumData.Orbit
