module

public import LogRank.DoubleMarkMixer
public import LogRank.FastInvChange

/-! The same geometric margin applies to a direct shared term and to a
change of the filter. The latter retains the squared separation factor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.DoubleMark

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {d k h s N : ℕ}
    {f v : Coef Z d} {t η X b : ℝ} {G H P B : Op Z d}
variable {A : Mixer Z d h}
variable (f : Coef Z d)

theorem note_estimate (hp : 1 ≤ h) (hh : h ≤ k) (hk : k+k = d)
    (hb : 0 ≤ b) (he : G * B = H) (hu : Moment.Contractive B)
    (hc : PairCost A ((4*((d:ℝ)+1))^(h+1)*b)) :
    (4096:ℝ)^h * sqMean d (note (rate d) G H f k h A) ≤
      b * energy (rate d) G f k d := by
  apply (mul_le_mul_of_nonneg_left (note_cost f (rate d) G H hh hk.le hc)
    (by positivity : (0:ℝ) ≤ 4096^h)).trans
  have hd := doubled_bound (rate d) f he hu (Nat.sub_add_cancel hh) hk.le
  rw [← mul_assoc ((k.descFactorial h:ℝ)^2)] at hd
  apply le_trans _ (mul_le_mul_of_nonneg_left hd hb)
  have hm := mixed_price hp hh (by omega : k ≤ d)
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm
    (vsq_nn (doubled (rate d) G H f (k-h) h))) hb)
  exact le_of_eq (by ring)

theorem coupon_direct (hp : 1 ≤ h) (hh : h ≤ k) (hk : k+k = d) (hc : Moment.Contractive H) :
    (4096:ℝ)^h * sqMean d (coupon (rate d) H H f k h) ≤ energy (rate d) H f k d := by
  have hi : Moment.Contractive (1 : Op Z d) := by intro x; simp [Moment.test]
  have ht : Cost (stack (shared H) h) ((4*((d:ℝ)+1))^(h+1)*1) := by
    rw [mul_one]
    exact (stack_cost (by positivity) (shared_cost hc) h).weaken (step_direct_le d h)
  exact (note_estimate f hp hh hk zero_le_one (Matrix.mul_one H) hi ht.pairs).trans_eq (one_mul _)

theorem coupon_change (hp : 1 ≤ h) (hh : h ≤ k) (hk : k+k = d)
    (he : G * B = H) (hu : Moment.Contractive B)
    (ht : Probe v b H) (hv : central v) (hf : FilterStep (hankel v) t P) :
    (4096:ℝ)^h * sqMean d (coupon (rate d) G H f k h - coupon (rate d) (G*P) H f k h) ≤
      (t*b^2) * energy (rate d) G f k d := by
  have hr := cost_one hf.short.trans
  have hs := shared_cost ht.short
  have hm : Cost (shared H * kronecker Pᵀ Pᵀ) ((d:ℝ)+1) := by
    simpa only [mul_one] using hs.comp (hr.kron hr zero_le_one) (by positivity)
  have ht' := hf.pos
  have hc := stack_diff (by simp) (by positivity) hs hm (ht.shared_diff hv hf) h
  rw [coupon_diff]
  apply note_estimate f hp hh hk (by positivity) he hu
  rw [pow_succ,mul_assoc]
  exact hc

end LogRank.Square.Fast.DoubleMark
