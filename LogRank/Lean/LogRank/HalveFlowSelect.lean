module

public import LogRank.HalveFlowScale
public import LogRank.HalveFlowBin

/-! Locate many heavy directions in the upper half of the singular spectrum. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.HalveFlow

open Finset Matrix Real Angle Moment
open scoped Classical

variable {K : ℕ} {t : ℝ}

private theorem room_top (hk : 10^10 ≤ K) (hn : 0 ≤ t)
    (ht : ((K:ℝ)^1206)⁻¹ < √t) :
    4 ≤ (K:ℝ)^3000 * t := by
  have h₀ : 4 ≤ (K:ℝ) := by linarith only [scale_large hk]
  have h₁ : (1:ℝ) ≤ K := by linarith only [h₀]
  have h₂ := pow_le_pow_left₀ (by positivity) ht.le 2
  rw [inv_pow, ← pow_mul, sq_sqrt hn] at h₂
  have h₃ : 1 ≤ (K:ℝ)^(1206*2)*t := by
    have h := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (K:ℝ)^(1206*2) by positivity)
    rwa [mul_inv_cancel₀ (by positivity : (K:ℝ)^(1206*2) ≠ 0)] at h
  calc
    4 ≤ (K:ℝ) * ((K:ℝ)^(1206*2)*t) := h₀.trans (le_mul_of_one_le_right (by positivity) h₃)
    _ = (K:ℝ)^(1206*2+1)*t := by rw [← mul_assoc, ← pow_succ']
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ h₁ (show 1206*2+1 ≤ 3000 by decide)) hn

private theorem tail_power (hk : 10^10 ≤ K) (hn : 0 ≤ t)
    (ht : ((K:ℝ)^1206)⁻¹ < √t) : 4 * (t / 4)^(K-1) ≤ t^K := by
  have h : (K:ℝ)^3000 ≤ 4^(K-1) := (scale_room hk).trans
    ((pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 4) (K/4)).trans
      (pow_le_pow_right₀ (by norm_num) (show K/4 ≤ K-1 by omega)))
  have ht' := (room_top hk hn ht).trans (mul_le_mul_of_nonneg_right h hn)
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  calc
    4 * t^(K-1) ≤ (4^(K-1) * t) * t^(K-1) :=
      mul_le_mul_of_nonneg_right ht' (by positivity)
    _ = t^K * 4^(K-1) := by
      rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (show 1 ≤ K by omega), mul_comm]

variable {L : Type} [Fintype L] {w : L → ℝ}

theorem upper_bin (hk : 10^10 ≤ K) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i ≤ 1) (u : L) (ht : ((K:ℝ)^1206)⁻¹ < √(w u)) :
    ∃ j : Fin K, 2^j.val ≤ K^3000 ∧ ∃ e : Fin (2^j.val) ↪ L,
      ∀ i, w u ≤ 4 * w (e i) ∧
        (∑ l, w l ^ K) ≤ (K:ℝ) * ((2^j.val:ℕ):ℝ) * (w (e i))^K := by
  let S := univ.filter fun i => w u ≤ 4 * w i
  let T := univ.filter fun i => ¬ w u ≤ 4 * w i
  let b := ∑ i, w i ^ K
  have hk' : 0 < (K:ℝ) := by linarith only [scale_large hk]
  have hu : 0 < w u := sqrt_pos.mp (lt_trans (by positivity) ht)
  have h₁ : w u ^ K ≤ b := single_le_sum (s := univ) (f := fun i => w i ^ K)
    (fun i _ => pow_nonneg (hw i) _) (mem_univ u)
  have hb : 0 < b := lt_of_lt_of_le (by positivity) h₁
  have hsum (R : Finset L) : ∑ i ∈ R, w i ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ R) (fun i _ _ => hw i)).trans hs
  have hcard : S.card ≤ K^3000 := by
    have hl : (S.card:ℝ) * w u ≤ 4 := by
      calc
        _ = ∑ _i ∈ S, w u := by rw [sum_const,nsmul_eq_mul]
        _ ≤ ∑ i ∈ S, 4 * w i := sum_le_sum fun i hi => (mem_filter.mp hi).2
        _ ≤ 4 := by rw [← mul_sum]; linarith only [hsum S]
    have hu' := le_of_mul_le_mul_right (hl.trans (room_top hk hu.le ht)) hu
    exact_mod_cast hu'

  have htail : ∑ i ∈ T, w i ^ K ≤ (w u/4)^(K-1) := by
    calc
      _ ≤ ∑ i ∈ T, (w u/4)^(K-1) * w i := by
        apply sum_le_sum
        intro i hi
        have hh : w i ≤ w u / 4 := by linarith only [(mem_filter.mp hi).2]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (hw i) hh (K-1)) (hw i))
        rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ K by omega)]
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_of_le_one_right (by positivity) (hsum T)
  have hadd : (∑ i ∈ S, w i ^ K) + (∑ i ∈ T, w i ^ K) = b :=
    sum_filter_add_sum_filter_not _ _ _
  have ht' : 3*b ≤ 4*∑ i ∈ S, w i ^ K := by
    linarith only [hadd,htail,tail_power hk hu.le ht,h₁]
  have hm : (1 + 2*((K/4:ℕ):ℝ))*b < ∑ i ∈ S, (K:ℝ) * w i ^ K := by
    have hl : (4:ℝ)*((K/4:ℕ):ℝ) ≤ K := by
      exact_mod_cast (show 4 * (K/4) ≤ K by omega)
    have hd : 4 * (1 + 2*((K/4:ℕ):ℝ)) < 3*(K:ℝ) := by
      linarith only [hl,scale_large hk]
    rw [← Finset.mul_sum]
    linarith only [mul_lt_mul_of_pos_right hd hb, mul_le_mul_of_nonneg_left ht' hk'.le]
  have hc : K^3000 ≤ 2^(K/4) := by exact_mod_cast scale_room hk
  obtain ⟨j,hj,e,he⟩ := bin_exists S (fun i => (K:ℝ)*w i^K) hb.le (K/4)
    (hcard.trans hc) hm
  have hd : Fintype.card (Fin (2^j)) ≤ Fintype.card (↥S) :=
    Fintype.card_le_of_injective (fun i => (⟨e i,(he i).1⟩ : ↥S))
      (fun i l h => e.injective (congrArg Subtype.val h))
  rw [Fintype.card_fin,Fintype.card_coe] at hd
  refine ⟨⟨j,by omega⟩, hd.trans hcard, e, fun i => ⟨(mem_filter.mp (he i).1).2,?_⟩⟩
  push_cast
  exact (he i).2.trans_eq (by change (2:ℝ)^j * _ = _ * (2:ℝ)^j * _; ring)

end LogRank.HalveFlow
