module

public import LogRank.FastInvRates

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {d k h : ℕ} {b t : ℝ} {G H P B : Op Z d}
    {A : Mixer Z d h} {v : Coef Z d}

variable (f : Coef Z d)

theorem note_estimate (hp : 1 ≤ h) (hh : h ≤ k) (hk : k+k = d)
    (hb : 0 ≤ b) (he : G * B = H) (hu : Moment.Contractive B)
    (hc : PairCost A ((4*((d:ℝ)+1))^(h+1)*b)) :
    reserve d * sqMean d (note (speed d) G H f k h A) ≤
      b * energy (speed d) G f k d := by
  apply (mul_le_mul_of_nonneg_left (note_cost f (speed d) G H hh hk.le hc)
    (reserve_pos d).le).trans
  have hd := doubled_bound (speed d) f he hu (Nat.sub_add_cancel hh) hk.le
  apply le_trans _ (mul_le_mul_of_nonneg_left hd hb)
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mixed_price hp hh (by omega : k ≤ d)) (vsq_nn _)) hb)
  exact le_of_eq (by ring)

theorem coupon_direct (hp : 1 ≤ h) (hh : h ≤ k) (hk : k+k = d) (hc : Moment.Contractive H) :
    reserve d * sqMean d (coupon (speed d) H H f k h) ≤ energy (speed d) H f k d := by
  have hi : Moment.Contractive (1 : Op Z d) := by intro x; simp [Moment.test]
  have ht : Cost (stack (shared H) h) ((4*((d:ℝ)+1))^(h+1)*1) := by
    rw [mul_one]
    exact (stack_cost (by positivity) (shared_cost hc) h).weaken (step_direct_le d h)
  exact (note_estimate f hp hh hk zero_le_one (Matrix.mul_one H) hi ht.pairs).trans_eq (one_mul _)

theorem coupon_change (hp : 1 ≤ h) (hh : h ≤ k) (hk : k+k = d)
    (he : G * B = H) (hu : Moment.Contractive B)
    (ht : Probe v b H) (hv : central v) (hf : FilterStep (hankel v) t P) :
    reserve d * sqMean d (coupon (speed d) G H f k h - coupon (speed d) (G*P) H f k h) ≤
      (t*b^2) * energy (speed d) G f k d := by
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

theorem short_comp {X Y : Op Z d} (hx : Moment.Contractive X) (hy : Moment.Contractive Y) :
    Moment.Contractive (X * Y) := deep_comp hx hy

theorem stage_factors (v : Coef Z d) {j m : ℕ} (hjm : j ≤ m) :
    ∃ B : Op Z d, stage v m * B = stage v j ∧ Moment.Contractive B := by
  induction hjm with
  | refl =>
    refine ⟨1,Matrix.mul_one _,?_⟩
    intro x
    simp [Moment.test]
  | step h ih =>
    obtain ⟨B,hB,hb⟩ := ih
    obtain ⟨P,hP,he⟩ := stage_transition v _
    refine ⟨P * B,?_,short_comp hP.short hb⟩
    rw [← Matrix.mul_assoc,he,hB]

end LogRank.Square.Fast
