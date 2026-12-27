import SevenActualShiftFormula
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2500000

private theorem sevenSlots_mem (j : ℕ) : j∈slots ↔ j=3 ∨ (5≤j ∧ j≤40 ∧ j≠39) := by
  simp [slots]
  omega

private theorem sevenSlot_half (j : ℕ) (hj : j∈slots) : j/2≤D j := by
  rw [sevenSlots_mem] at hj
  unfold D
  split <;> omega

private theorem sevenHigherSlot_mem (j l : ℕ) (hj : j∈slots) (hl : l∈sevenHigherRows (D j) (j/2)) :
    2*l+j%2∈slots := by
  rw [sevenSlots_mem] at hj ⊢
  have h := Finset.mem_filter.mp hl
  have hh := Finset.mem_range.mp h.1
  have hlt := h.2
  unfold D at hh
  split at hh <;> omega

def sevenActualBlock (y : ℕ→ℝ) (c γ Δ : ℝ) (j : ℕ) : Polynomial ℝ :=
  sevenTranslatedBlock (D j) (fun l=>y (2*l+j%2))
    (if j%2=0 then 1 else γ) c (if j%2=0 then 0 else Δ)

def sevenActualShift (y : ℕ→ℝ) (c γ Δ : ℝ) (j : ℕ) : ℝ :=
  sevenTranslatedShift (D j) (j/2) (fun l=>y (2*l+j%2))
    (if j%2=0 then 1 else γ) c (if j%2=0 then 0 else Δ)

/-- Exact original row: the translated coordinate is the raw coordinate
plus a shift depending only on strictly higher exposed slots. -/
theorem sevenActualBlock_coeff (y : ℕ→ℝ) (c γ Δ : ℝ) (j : ℕ) (hj : j∈slots) :
    (sevenActualBlock y c γ Δ j).coeff (j/2) = y j + sevenActualShift y c γ Δ j := by
  unfold sevenActualBlock sevenActualShift
  rw [sevenTranslatedBlock_coeff _ _ _ _ _ _ (sevenSlot_half j hj)]
  rw [show 2*(j/2)+j%2=j by omega]

private theorem sevenHigherRows_list (j : ℕ) (b : ℝ) :
    (∑ l∈sevenHigherRows (D j) (j/2), (Nat.choose l (j/2):ℝ)*b^(l-j/2)) =
      ((shift0Rows j).map (fun l=>(Nat.choose l (j/2):ℝ)*b^(l-j/2))).sum := by
  have hn : (shift0Rows j).Nodup := by unfold shift0Rows; exact (List.nodup_range).filter _
  rw [← List.sum_toFinset _ hn]
  congr 1
  unfold sevenHigherRows shift0Rows
  rw [List.toFinset_filter,List.toFinset_range]
  simp

/-- True normalized physical shift bound for all original 36 constrained
slots, using exactly |γ|=t² and |Δ|=tκ. -/
theorem sevenActualShift_bound (y : ℕ→ℝ) (c γ Δ b t κ : ℝ) (j : ℕ)
    (hj : j∈slots) (hy : ∀ l∈slots, |y l|≤1)
    (hc : |c|≤b) (hγ : |γ|=t^2) (hΔ : |Δ|=t*κ) :
    |sevenActualShift y c γ Δ j| ≤ realShiftBound j b t κ := by
  unfold sevenActualShift
  have h := sevenTranslatedShift_abs (D j) (j/2) (fun l=>y (2*l+j%2))
    (if j%2=0 then 1 else γ) c (if j%2=0 then 0 else Δ) b hc
    (fun l hl=>hy _ (sevenHigherSlot_mem j l hj hl))
  rw [sevenHigherRows_list] at h
  have he : D j+1-j/2=e j-1 := by unfold e; omega
  unfold realShiftBound
  rw [he] at h
  rw [show D j+2-j/2=e j by rfl] at h
  by_cases hpar : j%2=0
  · simp only [hpar,ite_true,abs_one,abs_zero,one_mul,zero_mul,add_zero] at h ⊢
    simpa only [mul_one] using h
  · simp only [hpar,ite_false,hγ,hΔ] at h ⊢
    rw [show D j+1=19 by simp [D,hpar]] at h
    refine h.trans_eq ?_
    generalize hz : ((shift0Rows j).map (fun l=>(Nat.choose l (j/2):ℝ)*b^(l-j/2))).sum = z
    ring

#print axioms sevenActualBlock_coeff
#print axioms sevenActualShift_bound
end
end ChapterSixVolume
