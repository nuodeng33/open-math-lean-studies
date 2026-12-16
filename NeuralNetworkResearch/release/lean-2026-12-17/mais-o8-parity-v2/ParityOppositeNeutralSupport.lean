import ParityOppositeNeutralChart

/-! Recover the true top prefix/suffix and its strict slope bin from the
one-tie original geometry. The endpoints at the outer price boundary
are deliberately left open-ended. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Mixed Finset
open MAIS.CoinLine.Parity.Original
attribute [local irreducible] live
set_option maxRecDepth 4096

theorem top_strict_prices_lt (i : Site) (hi : c i=L) : p i<L := by
  have hp := (encoded i).1
  have hn := (encoded i).2.2.2.1
  rw [hi] at hn
  omega

theorem top_support_chart {U : Hidden} {t : Site} (ht : g U t=0)
    (huniq : ∀ j, j≠t → g U j≠0) (hOff : c t≠L)
    (hTop : ∃ j : Site, c j=L ∧ 0<g U j) :
    let q := (p t:ℝ) -(U.2.2/U.2.1)*((L:ℝ)-c t)
    ∃ n : ℕ, 0<n ∧ n≤L ∧
      ((0<U.2.1 ∧ q<((L-n:ℕ):ℝ) ∧ (n<L → (((L-n)-1:ℕ):ℝ)<q) ∧
        (∀ i : Site, c i=L → (0<g U i ↔ L-n ≤ p i))) ∨
       (U.2.1<0 ∧ (((n-1:ℕ):ℝ)<q) ∧ (n<L → q<n) ∧
        (∀ i : Site, c i=L → (0<g U i ↔ p i<n)))) := by
  classical
  let q := (p t:ℝ) -(U.2.2/U.2.1)*((L:ℝ)-c t)
  let T := ((live L U).filter (fun i => c i=L)).image p
  have hmem (i : Site) (hc : c i=L) (hg : 0<g U i) : p i∈T :=
    mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_live.mpr hg,hc⟩,rfl⟩
  have hT : T.Nonempty := by obtain ⟨j,hc,hg⟩ := hTop; exact ⟨p j,hmem j hc hg⟩
  have hU := tie_price_nonzero ht huniq
  have hPrice (i : Site) (hc : c i=L) : g U i=U.2.1*((p i:ℝ)-q) := by
    rw [g,tie_slope_chart ht hU]
    simp only [x,hc,q]
    ring
  have hNZ (i : Site) (hc : c i=L) : g U i≠0 := by
    apply huniq
    intro h
    exact hOff ((congrArg c h).symm.trans hc)
  rcases lt_or_gt_of_ne hU with hneg|hpos
  · let m := T.max' hT
    obtain ⟨j,hj,hjm⟩ := mem_image.mp (max'_mem T hT)
    obtain ⟨hjg,hjc⟩ := mem_filter.mp hj
    change p j=m at hjm
    have hmp : m<L := by rw [←hjm]; exact top_strict_prices_lt j hjc
    have hjPos := mem_live.mp hjg
    rw [hPrice j hjc,hjm] at hjPos
    have hmq : (m:ℝ)<q := by
      by_contra! HH
      exact hjPos.not_ge (mul_nonpos_of_nonpos_of_nonneg hneg.le (by linarith))
    have plus (i : Site) (hc : c i=L) : 0<g U i ↔ p i≤m := by
      constructor
      · intro hi
        exact le_max' T _ (hmem i hc hi)
      · intro hi
        have h0 : (p i:ℝ)≤m := by exact_mod_cast hi
        rw [hPrice i hc]
        exact mul_pos_of_neg_of_neg hneg (sub_neg.mpr (h0.trans_lt hmq))
    refine ⟨m+1,by omega,by omega,Or.inr ⟨hneg,?_,?_,?_⟩⟩
    · simpa only [Nat.add_sub_cancel] using hmq
    · intro hn
      obtain ⟨i,hip,hic⟩ := (encoding_bijective (m+1) L hn.le (by decide : 1≤L) le_rfl (by omega)).exists
      have h := (plus i hic).not.mpr (show ¬p i≤m by rw [hip]; omega)
      have hiNeg := lt_of_le_of_ne (le_of_not_gt h) (hNZ i hic)
      rw [hPrice i hic,hip] at hiNeg
      by_contra! H
      exact hiNeg.not_ge (mul_nonneg_of_nonpos_of_nonpos hneg.le (by linarith))
    · intro i hi
      rw [plus i hi]
      omega
  · let m := T.min' hT
    obtain ⟨j,hj,hjm⟩ := mem_image.mp (min'_mem T hT)
    obtain ⟨hjg,hjc⟩ := mem_filter.mp hj
    change p j=m at hjm
    have hmp : m<L := by rw [←hjm]; exact top_strict_prices_lt j hjc
    have hjPos := mem_live.mp hjg
    rw [hPrice j hjc,hjm] at hjPos
    have hqm : q<(m:ℝ) := sub_pos.mp (pos_of_mul_pos_right hjPos hpos.le)
    have plus (i : Site) (hc : c i=L) : 0<g U i ↔ m ≤ p i := by
      constructor
      · intro hi
        exact min'_le T _ (hmem i hc hi)
      · intro hi
        have h0 : (m:ℝ)≤p i := by exact_mod_cast hi
        rw [hPrice i hc]
        exact mul_pos hpos (sub_pos.mpr (hqm.trans_le h0))
    refine ⟨L-m,by omega,by omega,Or.inl ⟨hpos,?_,?_,?_⟩⟩
    · rw [show L-(L-m)=m by omega]
      exact hqm
    · intro hn
      have hm : 0<m := by omega
      obtain ⟨i,hip,hic⟩ := (encoding_bijective (m-1) L (by omega) (by decide : 1≤L)
        le_rfl (by omega)).exists
      have h := (plus i hic).not.mpr (show ¬m≤p i by rw [hip]; omega)
      have hiNeg := lt_of_le_of_ne (le_of_not_gt h) (hNZ i hic)
      rw [hPrice i hic,hip] at hiNeg
      rw [show L-(L-m)=m by omega]
      by_contra! H
      exact hiNeg.not_ge (mul_nonneg hpos.le (by linarith))
    · intro i hi
      rw [show L-(L-m)=m by omega,plus i hi]

#print axioms top_support_chart
end MAIS.CoinLine.Parity.SingleTail
