import SevenActualPrefixSuccess
import SevenExtraCellActual
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2500000

private theorem actualExponent_ge (j:ℕ) (hj:j∈slots) : 2≤e j := by
  have hm : ∀ x:ℕ, x∈slots ↔ x=3 ∨ (5≤x ∧ x≤40 ∧ x≠39) := by
    intro x
    simp [slots]
    omega
  rw [hm] at hj
  unfold e D
  split <;> omega

/-- For every actual successful 36-row prefix, the translated even
coefficient and translated odd coefficient divided by gamma satisfy the
published cone window, with the correct original exponents. Both extra
rows are also controlled throughout the real cell. -/
theorem actualPrefix_coneWindow (n k:ℕ) (c γ Δ q t κ:ℝ)
    (hn:0<n) (ht0:0<t) (ht:t≤(A:ℝ)*n/B)
    (hk:(k:ℝ)/2880≤κ) (hq0:0≤q) (hq:q≤1)
    (hγ:|γ|=t^2) (hExtra:extra n k=true)
    (x:DescPrefix 36)
    (hx:x∈descPrefixGood (actualPrefixShift c γ Δ) (roundedPrefixRadius n k) 36) :
    (∀ j∈slots, |(sevenActualBlock (descY 36 x) c γ Δ j).coeff (j/2) /
      (if j%2=0 then 1 else γ)|≤((1123/100:ℝ)*κ/t)^e j) ∧
    t^7≤((1123/100:ℝ)*κ)^3 ∧ q*t^8/22≤((1123/100:ℝ)*κ)^4 := by
  refine ⟨?_,sevenExtra_cell_sound n k t q κ hExtra ht0.le ht hq0 hq hk⟩
  intro j hj
  have hi := List.idxOf_lt_length_of_mem hj
  have he := List.getElem_idxOf hi
  have hi36 : slots.idxOf j<36 := by simpa only [sevenSlots_length] using hi
  have hh := actualPrefixGood_coeff_bound n k 36 c γ Δ (by rw [sevenSlots_length]) x hx
    (slots.idxOf j) hi36
  have hslot : sevenSlotAt (slots.idxOf j)=j := by
    unfold sevenSlotAt
    rw [dite_eq_left hi,he]
  rw [show slots[slots.idxOf j]'(hi36.trans_le (by rw [sevenSlots_length]))=j from he,
    roundedPrefixRadius,hslot] at hh
  have hr := hh.trans (realRadius_lower n k j t κ hn ht0 ht hk)
  by_cases hpar:j%2=0
  · simpa only [hpar,ite_true,div_one,Nat.mul_zero,Nat.sub_zero,div_pow] using hr
  · have hj1:j%2=1 := by omega
    have hpow : e j-2+2=e j := by have := actualExponent_ge j hj; omega
    simp only [hpar,ite_false,abs_div,hγ,div_pow]
    calc
      _ ≤ (((1123/100:ℝ)*κ)^e j/t^(e j-2*(j%2)))/t^2 :=
        div_le_div_of_nonneg_right hr (sq_nonneg t)
      _ = _ := by rw [hj1,Nat.mul_one,div_div,←pow_add,hpow]

#print axioms actualPrefix_coneWindow
end
end ChapterSixVolume
