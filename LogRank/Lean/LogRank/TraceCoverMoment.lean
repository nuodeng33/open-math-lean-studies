module

public import LogRank.TraceCoverSelect

/-! Summing the first moment over every physical order gives the exact cost of the weighted Gaussian series. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.TraceCover

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q n r k h d m u l g a : ℕ}
open Angle Real
variable [Fintype X] [Fintype Y] [Fintype Z]
variable {t b c : ℝ} {f : X → Y → Bool} {z : X → Z → ℝ}

def charge (w : Z → ℕ) (v : Z → ℝ) (t : ℝ) (k : ℕ) :=
  ((k.factorial:ℝ)⁻¹*t^k)*(∑ p : Fin k → Z, (weight w p:ℝ)*∏ i, (v (p i))^2)

theorem series (w : Z → ℕ) (v : Z → ℝ) (t : ℝ) :
    HasSum (charge w v t) (t * energy w v * exp (t*(v ⬝ᵥ v))) := by
  have hz : charge w v t 0 = 0 := by simp [charge,weight]
  have he (k : ℕ) :
      charge w v t (k+1) = (t * energy w v) * ((t*(v ⬝ᵥ v))^k/(k.factorial:ℝ)) := by
    rw [charge,moment,Nat.factorial_succ,Nat.cast_mul,pow_succ,mul_pow]
    field_simp
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one,hz,sub_zero,he]
  exact (exp_series _).mul_left _

variable {w : Z → ℕ}

theorem Kraft.length (hw : Kraft w) (p : Fin k → Z) : k ≤ weight w p := by
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,weight] using
    sum_le_sum (s := univ) (fun i _ => hw.1 (p i))

theorem expand (v : Z → ℝ) (t : ℝ) (k : ℕ) :
    (t*(v ⬝ᵥ v))^k/(k.factorial:ℝ) =
    ((k.factorial:ℝ)⁻¹*t^k)*(∑ p : Fin k → Z, ∏ i, (v (p i))^2) := by
  rw [mul_pow,div_eq_inv_mul,← mul_assoc]
  simp only [dotProduct,Fintype.sum_pow,sq]

theorem Kraft.late (hw : Kraft w) (v : Z → ℝ) (ht : 0 ≤ t) (hk : d ≤ k) :
    d * ((t*(v ⬝ᵥ v))^k/(k.factorial:ℝ)) ≤ charge w v t k := by
  rw [expand,charge,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_right
    (by exact_mod_cast hk.trans (hw.length p)) (by positivity)

omit [Fintype X] in
theorem early (w : Z → ℕ) (i : X) (ht : 0 ≤ t) (d k : ℕ) :
    d * ((t*(z i ⬝ᵥ z i))^k/(k.factorial:ℝ) - select (light w d k) t z i i) ≤
      charge w (z i) t k := by
  rw [expand,select_eval,charge,← mul_sub,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [← sq,light,sum_filter,← sum_sub_distrib,Finset.mul_sum]
  refine sum_le_sum fun p _ => ?_
  split
  · rw [sub_self,mul_zero]
    positivity
  rw [sub_zero]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_not_ge ‹_›) (by positivity)

end LogRank.TraceCover
