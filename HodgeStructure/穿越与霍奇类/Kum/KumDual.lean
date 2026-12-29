import KumSynthesis
import Mathlib.Tactic.LinearCombination
namespace KumData.Orbit
open Finset
noncomputable section

def z (l : Lab) (j : Pt) : ℝ := (sRow l j : ℝ) / 5

def coef (i j : Pt) (b c d : ℝ) :=
    ((5*b/8 - 15*c/8)/8 + (15*c/8 - 15*d/4)/2 * (block i j:ℝ)
      + (if i=j then 15*d/2 else 0)) * 5

theorem linrow (l : Lab) (i : Pt) (b c d : ℝ) :
    dual l b c d i = ∑ j, coef i j b c d * z l j := by
  have u := congrArg (Int.cast (R := ℝ)) (units l).1
  have h₁ := congrArg (Int.cast (R := ℝ)) (split l i).1
  have h₂ := congrArg (Int.cast (R := ℝ)) (split l i).2
  simp only [foldCast,Int.cast_mul,Int.cast_ofNat,Int.cast_add,Int.cast_one] at u h₁ h₂
  have w (a x : ℝ) : a*5*(x/5)=a*x := by ring
  simp only [coef, z, w]
  simp only [add_mul, mul_assoc, ite_mul, zero_mul, sum_add_distrib,
    sum_ite_eq, mem_univ, ite_true, ← mul_sum]
  rw [u, ← h₂]
  unfold dual
  linear_combination -(15*d/4) * h₁

def UnitSpin (a b c d : ℝ) (μ v : Lab → ℝ) (p : Lab → Pt → ℝ) : Prop :=
  (∑ l, μ l) = 1 ∧
  (∑ l, μ l * (v l * (3/5))) = a ∧
  (∀ i j, (∑ l, μ l * (p l i * z l j)) = control i j b c d)

theorem plan (a b c d : ℝ) :
    UnitSpin a b c d (fun _ => 1/48) (fun _ => 5*a/3) (fun l => dual l b c d) := by
  refine ⟨?_,?_,?_⟩
  · norm_num [Lab]
  · rw [← mul_sum,first]
    ring
  · intro i j
    unfold z
    rw [← mul_sum,assemble]
    ring

end
end KumData.Orbit
