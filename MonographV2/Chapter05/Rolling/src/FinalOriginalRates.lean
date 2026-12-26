module
public import RollingFourier.EndToEnd
public import RollingFourier.AsymptoticBounds
@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset Real OriginalOuter OriginalIndex ActivationBudget
noncomputable section
/-- The actual interleaved replay's 16(b+B₀)/W bound is strictly stronger
than the 1/8 required by the terminal argument. -/
theorem actual_final_small_001 {M : Law} (r : RetainedLevel M) (K L W : ℝ)
    (D : ℕ) (hK : 1 ≤ K) (hL : 1 ≤ L) (hW : (2:ℝ)^22 * K ≤ W)
    (hD : D = ⌈128*K⌉₊+1)
    (hsmall : ∀ U : Finset ℤ, U.card < D →
      setMass r.out.w r.out.x U ≤ 16*((U.card:ℝ)+(canonB0 K L:ℝ))/W) :
    ∀ U : Finset ℤ, (U.card:ℝ) ≤ 128*K →
      setMass r.out.w r.out.x U ≤ (1:ℝ)/1000 := by
  intro U hU
  have hceil : U.card ≤ ⌈128*K⌉₊ := (Nat.cast_le (α:=ℝ)).1 (hU.trans (Nat.le_ceil _))
  have hL_pos : 0 < L := by linarith
  have H := hsmall U (by omega)
  have hb := final_small_set_rate K L W U.card (canonB0 K L) hK hL hW (by linarith) (canonB0_le K L (by linarith) hL_pos)
  exact H.trans (by norm_num at hb ⊢; exact hb)
/-- Depth with a merge remains ≤3 log₂ L once the scale is large, not just
the pure-sum depth. -/
theorem canonD_merge_log (L : ℝ) (hL : (2:ℝ)^100 ≤ L) :
    ((canonD L+1:ℕ):ℝ) ≤ 3 * logTwo L := by
  have hLp : 0 < L := (by positivity : (0:ℝ) < 2^100).trans_le hL
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let u := logTwo L
  have hu100 : (100:ℝ) ≤ u := by
    have h := Real.log_le_log (by positivity : (0:ℝ)<2^100) hL
    rw [Real.log_pow] at h
    exact (le_div_iff₀ hlog2).2 (by simpa [mul_comm] using h)
  have hu_pos : 0 < u := by linarith
  have hlog_u_le : Real.log u / Real.log 2 ≤ u := by
    rw [div_le_iff₀ hlog2]
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < u/2)
    rw [Real.log_div hu_pos.ne' (by norm_num)] at h
    have hlt : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have hgt : (1/2:ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    nlinarith only [h, hlt,hgt, hu_pos]
  have hX : 0 < (2:ℝ)^55*L*u := by positivity
  have hln : 0 ≤ Real.log ((2:ℝ)^55*L*u)/Real.log 2 := by
    apply div_nonneg (Real.log_nonneg _) hlog2.le
    have hL1 : (1:ℝ) ≤ L := by linarith [show (1:ℝ) ≤ 2^100 by norm_num]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hL1) (by linarith)
  have h := Nat.ceil_lt_add_one hln
  change (canonD L:ℝ) < Real.log ((2:ℝ)^55*L*u)/Real.log 2+1 at h
  rw [Real.log_mul (by positivity) hu_pos.ne',Real.log_mul (by positivity) hLp.ne',Real.log_pow,add_div,add_div,mul_div_cancel_right₀ _ hlog2.ne'] at h
  change (canonD L:ℝ) < (55:ℝ)+u+Real.log u/Real.log 2+1 at h
  push_cast
  linarith only [h,hlog_u_le,hu100]
theorem actual_final_pair_09 {M : Law} (r : RetainedLevel M) (K L : ℝ) (j : ℕ)
    (hK : 0 < K) (hL : (2:ℝ)^100 ≤ L) (hj : j ≤ canonD L+1)
    (hpair : ∀ z : ℤ, OriginalOuter.atom (r.out.combine r.out).w (r.out.combine r.out).x z ≤
      2*(1.01:ℝ)^j/(L*K)) :
    ∀ z : ℤ, OriginalOuter.atom (r.out.combine r.out).w (r.out.combine r.out).x z ≤ 1/(K*L^(9/10:ℝ)) := by
  intro z
  exact (hpair z).trans (final_self_convolution_rate L K j
    ((by norm_num : (2:ℝ)^20 ≤ 2^100).trans hL) hK
    ((Nat.cast_le.mpr hj).trans (canonD_merge_log L hL)))
theorem actual_preparation_count (K L : ℝ) (d : ℕ) (S : ℕ → Finset ℕ)
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hd : (d:ℝ) ≤ 3*(Real.log L/Real.log 2))
    (hS : ∀ j ∈ Icc 1 (d+1), (S j).card ≤ poolSize K L j) :
    (((Icc 1 (d+1)).biUnion S).card:ℝ) ≤ 644*K*L^(1/20:ℝ) := by
  have h1 := (Nat.cast_le (α:=ℝ)).2 (card_biUnion_le (s:=Icc 1 (d+1)) (t:=S))
  rw [Nat.cast_sum] at h1
  exact h1.trans ((Finset.sum_le_sum fun j hj => (Nat.cast_le (α:=ℝ)).2 (hS j hj)).trans
    (prep_sampling_gates_total K L d hK hL hd))
#print axioms actual_final_small_001
#print axioms actual_final_pair_09
#print axioms actual_preparation_count
end
end MultiplicationBudget.RollingFourier
