import SevenFGHigh
open Polynomial MultiplicationBudget Set
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section

theorem decode_zeroPad {n m:ℕ} (Z U:P) (v:Fin n→ℝ) (hm:n≤m) : decodeSlots Z U (fun i:Fin m=>zeroPad v i.val)=decodeSlots Z U v := by
  let f:=fun i:ℕ=>zeroPad v i • slotBasis Z U i
  calc
    _ = ∑ i∈Finset.range m,f i := by unfold decodeSlots; exact Fin.sum_univ_eq_sum_range f m
    _ = ∑ i∈Finset.range n,f i := by
      symm
      apply Finset.sum_subset (Finset.range_subset_range.mpr hm)
      intro i _ hi
      have hni:¬i<n:=by simpa [Finset.mem_range] using hi
      simp [f,zeroPad,hni]
    _ = _ := by
      rw [←Fin.sum_univ_eq_sum_range f]
      unfold decodeSlots
      apply Finset.sum_congr rfl
      intro i _
      simp [f,zeroPad,i.isLt]

theorem decode_convCoeff {n m r:ℕ} (Z U:P) (tau rho:ℝ) (a:Fin n→ℝ) (b:Fin m→ℝ) (hr:n+m-1≤r) (hu:U^2=tau•Z+rho•(1:P)) : decodeSlots Z U (fun k:Fin r=>convCoeff tau rho a b k.val)=decodeSlots Z U a*decodeSlots Z U b := by
  calc
    _ = ∑ i:Fin n,∑ j:Fin m,decodeSlots Z U (fun k:Fin r=>slotPairCoeff tau rho (a i) (b j) i.val j.val k.val) := by
      unfold decodeSlots convCoeff
      simp only [Finset.sum_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ i:Fin n,∑ j:Fin m,(a i•slotBasis Z U i.val)*(b j•slotBasis Z U j.val) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact decode_pairCoeff Z U tau rho (a i) (b j) _ _ (by omega) hu
    _ = _ := by
      unfold decodeSlots
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
#print axioms decode_zeroPad
#print axioms decode_convCoeff
end
end ChapterSixVolume
