import SevenActualCellProbability
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000

private theorem actualHigher_mem (j l:ℕ) (hj:j∈slots) (hl:l∈sevenHigherRows (D j) (j/2)) :
    2*l+j%2∈slots ∧ j<2*l+j%2 := by
  have hh := Finset.mem_filter.mp hl
  have hh1 := Finset.mem_range.mp hh.1
  have hh2 := hh.2
  have hm : ∀ x:ℕ, x∈slots ↔ x=3 ∨ (5≤x ∧ x≤40 ∧ x≠39) := by intro x; simp [slots]; omega
  rw [hm] at hj ⊢
  unfold D at hh1
  split at hh1 <;> omega

/-- Extending the descending prefix by its next actual coefficient
cannot change the shift of the current row or any earlier row. -/
theorem sevenActualShift_extend (n:ℕ) (x:DescPrefix n×ℝ) (hn:n<slots.length)
    (j:ℕ) (hj:j∈slots) (hge:slots[n]≤j) (c γ Δ:ℝ) :
    sevenActualShift (descY (n+1) x) c γ Δ j =
      sevenActualShift (descY n x.1) c γ Δ j := by
  unfold sevenActualShift sevenTranslatedShift
  have hsum : (∑ l∈sevenHigherRows (D j) (j/2),
      descY (n+1) x (2*l+j%2)*(Nat.choose l (j/2):ℝ)*(-c)^(l-j/2)) =
      ∑ l∈sevenHigherRows (D j) (j/2),
      descY n x.1 (2*l+j%2)*(Nat.choose l (j/2):ℝ)*(-c)^(l-j/2) := by
    apply Finset.sum_congr rfl
    intro l hl
    have h := actualHigher_mem j l hj hl
    rw [descY_preceding n x hn _ h.1 (hge.trans_lt h.2)]
  rw [hsum]

/-- Every successful original prefix simultaneously satisfies the true
translated coefficient inequalities at every processed slot. In
particular the full 36-row success event is not only a numerical test. -/
theorem actualPrefixGood_coeff_bound (n k len:ℕ) (c γ Δ:ℝ)
    (hlen:len≤slots.length) (x:DescPrefix len)
    (hx:x∈descPrefixGood (actualPrefixShift c γ Δ) (roundedPrefixRadius n k) len) :
    ∀ i (hi:i<len),
      |(sevenActualBlock (descY len x) c γ Δ (slots[i]'(hi.trans_le hlen))).coeff (slots[i]'(hi.trans_le hlen)/2)|≤
        roundedPrefixRadius n k i := by
  induction len with
  | zero => intro i hi; omega
  | succ len ih =>
    have hn : len<slots.length := Nat.lt_of_succ_le hlen
    change x.1∈descPrefixGood (actualPrefixShift c γ Δ) (roundedPrefixRadius n k) len ∧
      |x.2+actualPrefixShift c γ Δ len x.1|≤roundedPrefixRadius n k len at hx
    intro i hi
    by_cases he : i=len
    · subst i
      rw [sevenActualBlock_coeff _ _ _ _ _ (List.getElem_mem _),descY_current len x hn,
        sevenActualShift_extend len x hn _ (List.getElem_mem _) le_rfl]
      simpa only [actualPrefixShift,dite_eq_left hn] using hx.2
    · have hi' : i<len := by omega
      have hprev := ih (Nat.le_of_lt hn) x.1 hx.1 i hi'
      have hi'' : i<slots.length := hi'.trans hn
      have hgt := List.pairwise_iff_getElem.mp sevenSlots_desc i len hi'' hn hi'
      rw [sevenActualBlock_coeff _ _ _ _ _ (List.getElem_mem _)] at hprev ⊢
      rw [descY_preceding len x hn _ (List.getElem_mem _) hgt,
        sevenActualShift_extend len x hn _ (List.getElem_mem _) hgt.le]
      exact hprev

#print axioms sevenActualShift_extend
#print axioms actualPrefixGood_coeff_bound
end
end ChapterSixVolume
