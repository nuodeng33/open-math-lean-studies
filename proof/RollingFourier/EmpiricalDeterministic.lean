module
public import RollingFourier.RetainedChecks
public import RollingFourier.PairIdentity
@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset OriginalOuter
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A]

theorem retained_atom_le_scaled (S : Finset A) (hp : 0 < S.card)
    (Z : ℕ) (hT : Fintype.card A = S.card+Z) (x : A → ℤ) (z : ℤ) :
    OriginalOuter.atom (retainedWeight S) x z ≤
      (1+(Z:ℝ)/S.card) * OriginalOuter.atom (prefixWeight : A → ℝ) x z := by
  classical
  have h := retained_expectation S hp Z hT (fun i => if x i=z then (1:ℝ) else 0)
    (fun i => by split <;> norm_num)
  unfold OriginalOuter.atom
  simpa only [mul_ite,mul_one,mul_zero] using h

theorem retained_pair_atom_le_scaled (S : Finset A) (hp : 0 < S.card)
    (Z : ℕ) (hT : Fintype.card A = S.card+Z) (x : A → ℤ) (z : ℤ) :
    OriginalOuter.atom (prodWeight (retainedWeight S) (retainedWeight S)) (fun p => x p.1+x p.2) z ≤
      (1+(Z:ℝ)/S.card)^2 *
        OriginalOuter.atom (prodWeight (prefixWeight : A → ℝ) prefixWeight) (fun p => x p.1+x p.2) z := by
  classical
  have h := retained_pair_expectation S hp Z hT (fun p => if x p.1+x p.2=z then (1:ℝ) else 0)
    (fun p => by split <;> norm_num)
  unfold OriginalOuter.atom
  simpa only [mul_ite,mul_one,mul_zero] using h

theorem retained_selfconv_rate (B a ε : ℝ) (hB : 2 ≤ B) (ha : 0 < a)
    (hε : 0 ≤ ε) (he : ε ≤ 0.0001) :
    (1+ε)^2 * ((B+0.003)/a) ≤ (1.01*B)/a := by
  have H : (1+ε)^2 ≤ (1.0001:ℝ)^2 := pow_le_pow_left₀ (by linarith) (by linarith) _
  have H' := mul_le_mul_of_nonneg_right H (show 0 ≤ (B+0.003)/a by positivity)
  refine H'.trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by nlinarith) ha.le

theorem retained_merge_rate (B a ε : ℝ) (hB : 2 ≤ B) (ha : 0 < a)
    (_hε : 0 ≤ ε) (he : ε ≤ 0.0001) :
    (1+ε) * ((B+0.001)/a) ≤ (1.01*B)/a := by
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ ha.le
  calc
    _ ≤ (1.0001:ℝ)*(B+0.001) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := by linarith

theorem occupancy_rounding_rate (b b₀ k W : ℝ) (hb : 0 ≤ b) (hk : 1 ≤ k)
    (hW : 0 < W) (hceil : b₀ ≤ k+1) : 16*(b+b₀)/W ≤ 32*(b+k)/W := by
  exact div_le_div_of_nonneg_right (by linarith) hW.le
end
end MultiplicationBudget.RollingFourier
