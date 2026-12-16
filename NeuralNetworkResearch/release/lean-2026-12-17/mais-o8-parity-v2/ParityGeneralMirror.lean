import ParityGeneralShape
/-! # Ordinary mirrored pairs decide the negative-price orientation -/
noncomputable section
namespace MAIS.CoinLine.ParityGeneral
open Mixed Finset Filter Real Set
open scoped Topology
open Parity (State a u sep dominated_increment convergence_of_increment sign_persistence)

variable {L : ℕ} {ε : ℝ}


theorem live_value (i : Datum L) {U : Hidden} (hin : i ∈ live L U) : 0 < g U i := mem_live.mp hin

theorem swapped_gate {U : Hidden} {i j : Datum L} (hs : swapped 0 i j) :
    g U j-g U i = ((c i:ℝ)-p i)*(U.2.1-U.2.2) := by
  unfold g gate x
  simp only [show p j = c i by simpa using hs.1,show c j = p i by simpa using hs.2]
  ring

theorem lambda_neg_price (hp : Epsilon ε) {U : Hidden} {l : ℝ} (hL : 8 ≤ L)
    (hs : widthShape L U l) (hb : U.2.1 < 0) (he : balanced L ε U) :
    1 < l := by
  by_contra! hn
  have hz : U.2.1 ≤ U.2.2 := by
    rw [hs.2]
    simpa only [one_mul] using mul_le_mul_of_nonpos_right hn hb.le
  obtain ⟨j,⟨hpj,hcj⟩,_⟩ := encoding_bijective (L:=L) 0 1 (Nat.zero_le _) le_rfl (by omega) (by decide)
  have ht : j ∈ posMask L U := by
    refine mem_filter.mpr ⟨mem_live.mpr ?_,by simp [hpj,hcj]⟩
    rw [shape_gate hs,hpj,hcj]
    have hh : (4:ℝ) ≤ hR L := by exact_mod_cast half_width hL
    exact mul_pos_of_neg_of_neg hb (by norm_num; linarith only [hh,hn])
  have hg := balance_on_mask he
  have hsum : (∑ i ∈ posMask L U, weight ε i*g U i) =
      ∑ i ∈ negMask L U, weight ε i*g U i := by
    apply sub_eq_zero.mp
    simp only [posMask,negMask,sum_filter,←sum_sub_distrib]
    refine (sum_congr rfl ?_).trans hg
    intro i _
    rcases lt_or_gt_of_ne (encoded i).2.2.2.1 with h|h
    · simp [label,h,h.not_gt,mul_assoc]
    · simp [label,h,h.not_gt,mul_assoc]
  let P := (posMask L U).erase j
  have hf (i : Datum L) (hi : i ∈ negMask L U) :
      ∃ k ∈ P, swapped 0 i k ∧ weight ε i*g U i ≤ weight ε k*g U k := by
    obtain ⟨hi,hic⟩ := mem_filter.mp hi
    have hx := encoded i
    obtain ⟨k,hk⟩ := swap_exists i (d:=0) (by simpa using hx.2.2.1) (by simpa using hx.2.1.trans hic.le)
      (by simpa using hx.1)
    have hkp : p k = c i := by simpa using hk.1
    have hkc : c k = p i := by simpa using hk.2
    have ha : g U i ≤ g U k := by
      have hh := swapped_gate (U:=U) hk
      have hv : (c i:ℝ) ≤ p i := by exact_mod_cast hic.le
      change _ = ((c i:ℝ)-p i)*(U.2.1-U.2.2) at hh
      linarith only [hh,mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hv) (sub_nonpos.mpr hz)]
    have hu := mem_live.mp hi
    have hlt : k ≠ j := by
      intro heq
      rw [heq,hpj] at hkp
      have := hx.2.1
      omega
    refine ⟨k,mem_erase.mpr ⟨hlt,mem_filter.mpr ⟨mem_live.mpr (hu.trans_le ha),
      by rwa [hkp,hkc]⟩⟩,hk,?_⟩
    rw [negative_plain hic]
    exact mul_le_mul (weight_lb hp.2 k) ha hu.le (weight_pos hp.1 hp.2 k).le
  choose! fn hfm hfs hfl using hf
  have him : Set.InjOn fn (↑(negMask L U) : Set (Datum L)) := by
    intro i hi k hk h
    apply swap_inj (hfs i hi)
    rw [h]
    exact hfs k hk
  have hcomp : (∑ i ∈ negMask L U, weight ε i*g U i) ≤ ∑ i ∈ P, weight ε i*g U i := calc
    _ ≤ ∑ i ∈ negMask L U, weight ε (fn i)*g U (fn i) := sum_le_sum hfl
    _ = ∑ k ∈ (negMask L U).image fn, weight ε k*g U k := (sum_image (f:=fun k => weight ε k * g U k) him).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (by rintro k hk;obtain ⟨i,hi,rfl⟩ := mem_image.mp hk;exact hfm i hi)
      (fun i hi _ => mul_nonneg (weight_pos hp.1 hp.2 i).le
        (mem_live.mp (mem_filter.mp (mem_of_mem_erase hi)).1).le)
  have hsplit := sum_erase_add (s:=posMask L U) (f:=fun i => weight ε i*g U i) ht
  have hpos := mul_pos (weight_pos hp.1 hp.2 j) (mem_live.mp (mem_filter.mp ht).1)
  unfold P at hcomp
  linarith only [hsplit,hcomp,hpos,hsum]

#print axioms lambda_neg_price


end MAIS.CoinLine.ParityGeneral
