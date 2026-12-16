import ParityRayFamilies
/-! Uniform strict charge monotonicity: a 100 × 73 subrectangle
forces a gain greater than the entire unmatched price-zero column. -/
namespace MAIS.CoinLine.ParityIsolation.Select
open Finset
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
set_option maxRecDepth 4096
set_option maxHeartbeats 700000


def cone (v u a : ℤ) : Prop :=
  0 ≤ a ∧ 0 ≤ a+u ∧ ((0 ≤ u ∧ 0 ≤ v+601*u) ∨ (u ≤ 0 ∧ 0 ≤ v))

private theorem min_form {x y : ℤ} (h : y ≤ x) :
    max x 0 - max y 0 = min (max x 0) (x-y) := by omega

private theorem form {v u a : ℤ} (hc : cone v u a) {i j : ℕ} (h : i < j) :
    sides v u a i j =
    min (posH v u a (j+1) (i+1)) ((a+u)*((j:ℤ)-i)) := by
  rw [sides,if_pos h]
  unfold posH
  push_cast
  have hd : 0 ≤ (a+u)*((j:ℤ)-i) := mul_nonneg hc.2.1 (by omega)
  rw [min_form (by linarith only [hd])]
  congr 1
  ring

private theorem subcone {v u a a' : ℤ} (hc : cone v u a) (ha : a ≤ a') :
    cone v u a' := ⟨le_trans hc.1 ha, le_trans hc.2.1 (by omega),hc.2.2⟩

private theorem gain {v u a a' : ℤ} (hc : cone v u a) (ha : a ≤ a')
    {i j : ℕ} (hi : i < 827) : 0 ≤ sides v u a' i j - sides v u a i j := by
  by_cases h : i < j
  · rw [form hc h,form (subcone hc ha) h]
    apply sub_nonneg.mpr
    refine min_le_min ?_ (mul_le_mul_of_nonneg_right (add_le_add_right ha _) (by omega))
    exact max_le_max (add_le_add_left (mul_le_mul_of_nonneg_right ha (by omega)) _) le_rfl
  · simp [sides,h]

private theorem gain_rect {v u a a' : ℤ} (hc : cone v u a) (ha : a ≤ a')
    {i j : ℕ} (hi : i < 100) (hj : j ∈ Ico 627 700) :
    500*(a'-a) ≤ sides v u a' i j - sides v u a i j := by
  obtain ⟨hj,hj'⟩ := mem_Ico.mp hj
  have h : i < j := by omega
  rw [form hc h,form (subcone hc ha) h]
  have hp : 0 ≤ v+u*((j:ℤ)+1)+a*(827-((i:ℤ)+1)) := by
    rcases hc with ⟨ha',hs,⟨hu,hv⟩|⟨hu,hv⟩⟩
    · linarith only [hv,mul_nonneg hu (by omega : 0 ≤ (j:ℤ)+1-601),
        mul_nonneg ha' (by omega : 0 ≤ 827-((i:ℤ)+1))]
    · linarith only [hv,mul_nonneg hs (by omega : 0 ≤ (j:ℤ)+1),
        mul_nonneg ha' (by omega : 0 ≤ 827-((i:ℤ)+1)-((j:ℤ)+1))]
  unfold posH
  push_cast
  have hx : 500*(a'-a) ≤ (v+u*((j:ℤ)+1)+a'*(827-((i:ℤ)+1))) -
      (v+u*((j:ℤ)+1)+a*(827-((i:ℤ)+1))) := by
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (by omega : 0 ≤ 827-((i:ℤ)+1)-500)]
  have hy : 500*(a'-a) ≤ (a'+u)*((j:ℤ)-i)-(a+u)*((j:ℤ)-i) := by
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (by omega : 0 ≤ (j:ℤ)-i-500)]
  omega

private theorem rect_total {v u a a' : ℤ} (hc : cone v u a) (ha : a ≤ a') :
    3650000*(a'-a) ≤ (∑ i ∈ range 827, ∑ j ∈ range 827, sides v u a' i j) -
      ∑ i ∈ range 827, ∑ j ∈ range 827, sides v u a i j := by
  let G := fun i j => sides v u a' i j - sides v u a i j
  simp_rw [←sum_sub_distrib]
  have hs : Ico 627 700 ⊆ range 827 := by
    intro j hj; exact mem_range.mpr (by have := mem_Ico.mp hj;omega)
  calc
    _ = ∑ _i ∈ range 100, ∑ _j ∈ Ico 627 700, 500*(a'-a) := by
      rw [sum_const,sum_const,card_range,Nat.card_Ico];norm_num;ring
    _ ≤ ∑ i ∈ range 100, ∑ j ∈ range 827, G i j := by
      refine sum_le_sum fun i hi => ?_
      have h := mem_range.mp hi
      exact le_trans (sum_le_sum fun j hj => gain_rect hc ha h hj)
        (sum_le_sum_of_subset_of_nonneg hs fun j _ _ => gain hc ha (by omega))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by decide : 100 ≤ 827))
      fun i hi _ => sum_nonneg fun _ _ => gain hc ha (mem_range.mp hi)

theorem strict_deficit {v u a a' : ℤ} (hc : cone v u a) (ha : a < a') :
    deficit v u a < deficit v u a' := by
  have h0 : (∑ i ∈ range 827, posH v u a' 0 (i+1)) -
      (∑ i ∈ range 827, posH v u a 0 (i+1)) ≤ 683929*(a'-a) := by
    rw [←sum_sub_distrib]
    calc
      _ ≤ ∑ _i ∈ range 827, 827*(a'-a) := by
        refine sum_le_sum fun i hi => ?_
        unfold posH
        push_cast
        have hg : a'*(827-((i:ℤ)+1)) - a*(827-((i:ℤ)+1)) ≤ 827*(a'-a) := by
          linarith only [mul_nonneg (sub_nonneg.mpr ha.le) (by omega : 0 ≤ (i:ℤ)+1)]
        omega
      _ = _ := by rw [sum_const,card_range];norm_num;ring
  rw [pair_eq,pair_eq]
  linarith only [rect_total hc ha.le,h0,ha]

theorem scale_deficit (v u a m : ℤ) (hm : 0 ≤ m) :
    deficit (m*v) (m*u) (m*a) = m*deficit v u a := by
  unfold deficit
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hp : posH (m*v) (m*u) (m*a) j (i+1) = m*posH v u a j (i+1) := by
    unfold posH
    rw [mul_max_of_nonneg _ _ hm,mul_zero]
    congr 1
    ring
  unfold signedH
  simp only [hp,mul_sub,mul_ite,mul_zero]

#print axioms strict_deficit
#print axioms scale_deficit
end MAIS.CoinLine.ParityIsolation.Select
