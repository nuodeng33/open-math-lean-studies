import ParityTight

/-! Visible balanced endpoints with no strictly active top input. Only the
nonpositive price slope is needed to control their Gaussian cost. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Finset Mixed Real
variable {U : Hidden}

def NoTop (U : Hidden) := ∀ i : Site, c i=L → g U i ≤ 0

def tall (U : Hidden) (i : Site) := weight eps i * max (g U i) 0
theorem tall_nn (U : Hidden) (i : Site) : 0 ≤ tall U i :=
  mul_nonneg (weight_pos input.2.2.1 input.2.2.2.1.le i).le (le_max_right _ _)

attribute [local irreducible] positive negative positives negatives live

theorem tall_balance (hb : balanced U) :
    ∑ i ∈ positives U, tall U i = ∑ i ∈ negative, tall U i := by
  have he : (∑ i : Site, label i * tall U i) = 0 := by
    apply Eq.trans _ hb
    apply sum_congr rfl
    intro i _
    unfold tall;ring
  rw [signed_sum] at he
  apply Eq.trans _ (sub_eq_zero.mp he)
  apply sum_subset (fun i hi => (pos_iff (i:=i)).mpr ((memP (i:=i) (u:=U)).mp hi).2)
  intro i hi hi'
  have hn : g U i ≤ 0 := le_of_not_gt fun h =>
    hi' ((memP (u:=U) (i:=i)).mpr ⟨h,(pos_iff (i:=i)).mp hi⟩)
  rw [tall,max_eq_right hn,mul_zero]

theorem positive_present (hb : balanced U) (hl : ∃ i : Site, 0 < g U i) :
    (positives U).Nonempty := by
  obtain ⟨i,hi⟩ := hl
  rcases lt_or_gt_of_ne (encoded i).2.2.2.1 with h|h
  · exact ⟨i,(memP (u:=U) (i:=i)).mpr ⟨hi,h⟩⟩
  have hp : 0 < tall U i :=
    mul_pos (weight_pos input.2.2.1 input.2.2.2.1.le i) (hi.trans_le (le_max_left _ _))
  have hs : 0 < ∑ j ∈ positives U, tall U j :=
    (hp.trans_le (single_le_sum (f:=tall U) (fun j _ => tall_nn _ _)
      ((neg_iff (i:=i)).mpr h))).trans_eq (tall_balance hb).symm
  exact nonempty_of_sum_ne_zero hs.ne'

theorem off_top_weight {i : Site} (hi : c i ≠ L) :
    weight eps i = eps/(L:ℝ)^2 := by
  have h : i.1.val ≠ 0 := mt (encoded i).2.2.2.2.mp hi
  rw [weight,if_neg h,zero_add]

theorem no_top_price (ht : NoTop U) (hb : balanced U)
    (hl : ∃ i : Site, 0 < g U i) (hv : 0 ≤ gate U (probe L)) : U.2.1 ≤ 0 := by
  by_contra! hp
  have hc : U.2.2 < 0 := lt_of_not_ge fun hh => no_upward_balance hp hh hv hb
  let D := eps/(L:ℝ)^2 * U.2.1
  have hD : 0 < D := mul_pos (div_pos input.2.2.1 (by norm_num [L])) hp
  have hswap (i : Site) (hi : i ∈ positives U) :
      ∃ j ∈ negative, swapped 1 i j ∧ tall U i + D ≤ tall U j := by
    obtain ⟨hgi,hpc⟩ := (memP (u:=U) (i:=i)).mp hi
    have hct : c i < L := lt_of_le_of_ne (encoded i).2.2.1 (fun e => hgi.not_ge (ht i e))
    obtain ⟨j,hj⟩ := swap_exists i (d:=1) hct (by omega) (by omega)
    have hn : j ∈ negative := (neg_iff (i:=j)).mpr (by rw [hj.1,hj.2];omega)
    refine ⟨j,hn,hj,?_⟩
    have hg : g U i + U.2.1 ≤ g U j := by
      have he : (p i:ℝ)+1 ≤ c i := by exact_mod_cast hpc
      have hq := mul_nonneg (sub_nonneg.mpr (hc.le.trans hp.le)) (sub_nonneg.mpr he)
      simp only [g,gate,x,hj.1,hj.2,Nat.cast_add,Nat.cast_one]
      linarith only [hq,hp]
    unfold D
    rw [tall,tall,off_top_weight (i:=i) hct.ne,neg_weight hn,max_eq_left hgi.le,←mul_add]
    exact mul_le_mul_of_nonneg_left (hg.trans (le_max_left _ _))
      (div_nonneg input.2.2.1.le (sq_nonneg _))
  have hs := swap_sum 1 (positives U) negative (fun i => tall U i + D) (tall U)
    (fun j _ => tall_nn _ _) hswap
  rw [sum_add_distrib,tall_balance hb] at hs
  exact not_le.mpr (lt_add_of_pos_right _ (sum_pos (fun _ _ => hD) (positive_present hb hl))) hs

end MAIS.CoinLine.Parity
