module

public import LogRank.HalveFlowCharge
public import LogRank.HalveFlowShrink
public import LogRank.HalveFlowSelect

/-! Dyadic weighted singular frames witnessing the trace decrease on either side. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.HalveFlow

open Finset Matrix Real Angle Moment
open scoped Classical

open StatePick

variable {H L : Type} [Fintype H] [Fintype L] {A : Matrix H L ℝ} {K m : ℕ}

private theorem trace_le_one (W : View (Aᵀ * A)) (hk : 0 < K)
    (hs : ∑ i, W.d i ≤ 1) :
    pot K A ≤ 1 := by
  rw [pot,trace_power W]
  apply le_trans _ hs
  apply sum_le_sum
  intro i hi
  have ht := (single_le_sum (s := univ) (f := W.d) (fun j _ => W.nn j) hi).trans hs
  simpa only [pow_one] using pow_le_pow_of_le_one (W.nn i) ht hk

theorem choose (hk : 10^10 ≤ K) (A : Matrix H L ℝ)
    (hm : mass A ≤ 1) (ht : ¬ opLE A (((K:ℝ)^1206)⁻¹)) :
    ∃ j l : Fin K, ∃ U V ρ,
      Good K A (2^j.val) (((2:ℝ)^l.val)⁻¹) U V ρ := by
  have hne := threshold_fail ht
  let W := see (gram_psd A)
  obtain ⟨u,_,hmax⟩ := exists_max_image univ W.d univ_nonempty
  have htop (i : L) : W.d i ≤ W.d u := hmax i (mem_univ i)
  have hlarge : ((K:ℝ)^1206)⁻¹ < √(W.d u) := by
    by_contra! h
    apply ht
    intro x
    exact (spectral_ceiling W.O W.d W.left W.eq htop x).trans
      (mul_le_mul_of_nonneg_right (sqrt_le_iff.mp h).2 (nn x))
  have huu : 0 < W.d u := sqrt_pos.mp (lt_trans (by positivity) hlarge)
  have hsum : ∑ i, W.d i ≤ 1 := by
    rw [W.sum_d,trace_mul_comm]
    exact hm
  have hu : W.d u ≤ 1 :=
    (single_le_sum (s := univ) (f := W.d) (fun j _ => W.nn j) (mem_univ u)).trans hsum
  have hsqrt : √(W.d u) ≤ 1 := (sqrt_le_iff.mpr ⟨by norm_num,by simpa using hu⟩)

  obtain ⟨l,hl,ha,hb⟩ := level_exists hk hlarge hsqrt
  obtain ⟨j,hj,e,he⟩ := upper_bin hk W.nn hsum u hlarge
  have hk' : 0 < K := by omega
  have ht' : W.d u ^ K ≤ pot K A := by
    rw [pot,trace_power W]
    exact single_le_sum (s := univ) (f := fun i => W.d i ^ K)
      (fun i _ => pow_nonneg (W.nn i) _) (mem_univ u)
  have hp := lt_of_lt_of_le (pow_pos huu K) ht'
  have hh (i : Fin (2^j.val)) :
      pot K A ≤ (K:ℝ) * ((2^j.val:ℕ):ℝ) * W.d (e i) ^ K := by
    rw [pot,trace_power W]
    exact (he i).2
  let S : Pick K A (2^j.val) := ⟨W,u,e,huu,by positivity,htop,fun i => (he i).1,hh⟩
  have hr : ((2:ℝ)^l.val)⁻¹ / 2 ≤ S.rho := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    rw [mul_comm]
    exact hl.trans S.cmp
  exact ⟨j,l,S.U,S.V,S.rho,hj,by positivity,hb,hl.trans hsqrt,hr,
    S.massU,S.massV,S.opU,S.opV,S.pair,S.op _ S.cmp,S.op _ ha,hp,
    price_lower hk hlarge huu.le ht',log_nonpos hp.le (trace_le_one W hk' hsum),
    S.left hk',S.right hk'⟩

end LogRank.HalveFlow
