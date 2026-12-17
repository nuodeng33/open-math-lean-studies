module

public import MAISO2Moments

@[expose] public section

/-! A geometric tail for signed moment tests. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)] {Q I : Type} [Fintype I]
variable {ζ : ℝ} {n : ℕ} {g : Payoff Q K}


theorem tail_energy {C : ℝ} (hc : 1 ≤ C) {k : ℕ} (w z : I → ℝ)
    (hw : ∑ i, |w i| ≤ 2*C^k) (hz : ∀ i, |z i| ≤ 1/(2*C))
    (hzero : ∀ j ≤ k, moment w z j = 0) (n : ℕ) :
    energy w z n ≤ 2*(1/4:ℝ)^k := by
  have cp : 0 < C := lt_of_lt_of_le zero_lt_one hc
  have hm (j : ℕ) (hj : k ≤ j) : moment w z j ^ 2 ≤ 4*(1/4:ℝ)^j := by
    have hu : |moment w z j| ≤ 2*(1/2:ℝ)^j := by
      unfold moment
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ i, |w i| * (1/(2*C))^j := Finset.sum_le_sum (fun i _ => by
          rw [abs_mul,abs_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hz i) j)
            (abs_nonneg _))
        _ = (∑ i, |w i|)*(1/(2*C))^j := (Finset.sum_mul _ _ _).symm
        _ ≤ (2*C^j)*(1/(2*C))^j := mul_le_mul_of_nonneg_right
          (hw.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc hj) zero_le_two))
          (by positivity)
        _ = _ := by rw [mul_assoc,←mul_pow,show C*(1/(2*C)) = (1:ℝ)/2 by field_simp]
    have hp := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs,mul_pow,←pow_mul,mul_comm j, pow_mul,
      show (1/2:ℝ)^2 = 1/4 by norm_num] at hp
    norm_num at hp ⊢
    exact hp
  have hsmall (m : ℕ) (hm : m ≤ k) : energy w z m = 0 :=
    Finset.sum_eq_zero (fun j hj => by
      rw [hzero j (by have := Finset.mem_range.mp hj; omega)]; norm_num)
  rcases le_total n k with h|h
  · rw [hsmall n h]; positivity
  suffices hh : energy w z n+ (4/3:ℝ)*(1/4:ℝ)^n ≤ (4/3:ℝ)*(1/4:ℝ)^k from
    by linarith [show (0:ℝ)≤(1/4:ℝ)^n by positivity,show (0:ℝ)≤(1/4:ℝ)^k by positivity]
  induction n,h using Nat.le_induction with
  | base => rw [hsmall k le_rfl,zero_add]
  | succ m h ih =>
    have he : energy w z (m+1) = energy w z m + moment w z (m+1)^2 :=
      Finset.sum_range_succ _ _
    have hb := hm (m+1) (by omega)
    rw [pow_succ (1/4:ℝ) m] at hb
    rw [he,pow_succ (1/4:ℝ) m]
    linarith

#print axioms tail_energy

end
end MAIS.O2.Radius
