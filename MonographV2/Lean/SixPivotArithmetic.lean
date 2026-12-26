import SixConvolution
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section

/-- No translated pair contributes above its ordinary weighted slot.
The shifted kappa term only moves down, never up. -/
theorem slotPairCoeff_zeroAbove (tau kap a b:ℝ) (i j k:ℕ) (h:i+j<k) :
    slotPairCoeff tau kap a b i j k=0 := by
  have h1:k≠i+j:=by omega
  have h2:k+2≠i+j:=by omega
  simp [slotPairCoeff,h1,h2]

theorem slotPairCoeff_add_left (tau kap a a' b:ℝ) (i j k:ℕ) :
    slotPairCoeff tau kap (a+a') b i j k =
      slotPairCoeff tau kap a b i j k+slotPairCoeff tau kap a' b i j k := by
  by_cases h:i%2=1 ∧ j%2=1 <;> by_cases hk:k=i+j <;> by_cases h2:k+2=i+j <;> simp [slotPairCoeff,h,hk,h2] <;> ring

theorem slotPairCoeff_comm (tau kap a b:ℝ) (i j k:ℕ) :
    slotPairCoeff tau kap a b i j k = slotPairCoeff tau kap b a j i k := by
  by_cases h:i%2=1 ∧ j%2=1
  · simp only [slotPairCoeff,h,Nat.add_comm j i]
    split <;> split <;> ring
  · have h':¬(j%2=1 ∧ i%2=1):=fun h'=>h ⟨h'.2,h'.1⟩
    simp only [slotPairCoeff,h,h',ite_false,Nat.add_comm j i]
    split <;> ring

theorem slotConvolution_add_left {n m:ℕ} (tau kap:ℝ) (a a':Fin n→ℝ) (b:Fin m→ℝ) :
    slotConvolution tau kap (a+a') b=
      slotConvolution tau kap a b+slotConvolution tau kap a' b := by
  funext k
  unfold slotConvolution
  simp only [Pi.add_apply,slotPairCoeff_add_left,Finset.sum_add_distrib]

/-- A delta change to the jth left input. -/
def slotDelta {n:ℕ} (j:Fin n) (d:ℝ) : Fin n→ℝ :=
  fun i=>if i=j then d else 0

theorem slotConvolution_delta {n m:ℕ} (tau kap:ℝ) (j:Fin n) (d:ℝ)
    (b:Fin m→ℝ) (k:Fin (n+m)) :
    slotConvolution tau kap (slotDelta j d) b k=
      ∑ l:Fin m,slotPairCoeff tau kap d (b l) j.val l.val k.val := by
  unfold slotConvolution
  rw [Finset.sum_eq_single j]
  · simp [slotDelta]
  · intro i _ hi
    simp [slotDelta,hi,slotPairCoeff]
  · simp

theorem slotConvolution_delta_zeroAbove {n m:ℕ} (tau kap:ℝ) (j:Fin n) (d:ℝ)
    (b:Fin m→ℝ) (k:Fin (n+m)) (h:j.val+m≤k.val) :
    slotConvolution tau kap (slotDelta j d) b k=0 := by
  rw [slotConvolution_delta]
  apply Finset.sum_eq_zero
  intro l _
  exact slotPairCoeff_zeroAbove _ _ _ _ _ _ _ (by omega)

theorem slotConvolution_delta_topEven {n m:ℕ} (tau kap:ℝ) (j:Fin n) (d:ℝ)
    (b:Fin m→ℝ) (l:Fin m) (k:Fin (n+m))
    (hl:l.val+1=m) (he:l.val%2=0) (hk:k.val=j.val+l.val) :
    slotConvolution tau kap (slotDelta j d) b k=d*b l := by
  rw [slotConvolution_delta,Finset.sum_eq_single l]
  · simp [slotPairCoeff,he,hk]
  · intro r _ hr
    have hlt:r.val<l.val:=by
      have hn:r.val≠l.val:=fun h=>hr (Fin.ext h)
      omega
    exact slotPairCoeff_zeroAbove _ _ _ _ _ _ _ (by omega)
  · simp

theorem slotConvolution_update_left_above {n m:ℕ} (tau kap:ℝ)
    (a:Fin n→ℝ) (b:Fin m→ℝ) (j:Fin n) (r:ℝ) (k:Fin (n+m))
    (hk:j.val+m≤k.val) :
    slotConvolution tau kap (Function.update a j r) b k=
      slotConvolution tau kap a b k := by
  have h:Function.update a j r=a+slotDelta j (r-a j):=by
    funext l; by_cases hh:l=j
    · subst l; simp [slotDelta]
    · simp [slotDelta,hh]
  rw [h,slotConvolution_add_left]
  simp [slotConvolution_delta_zeroAbove tau kap j (r-a j) b k hk]

theorem slotConvolution_update_left_topEven {n m:ℕ} (tau kap:ℝ)
    (a:Fin n→ℝ) (b:Fin m→ℝ) (j:Fin n) (r:ℝ) (l:Fin m) (k:Fin (n+m))
    (hl:l.val+1=m) (he:l.val%2=0) (hk:k.val=j.val+l.val) :
    slotConvolution tau kap (Function.update a j r) b k=
      slotConvolution tau kap a b k+(r-a j)*b l := by
  have h:Function.update a j r=a+slotDelta j (r-a j):=by
    funext l; by_cases hh:l=j
    · subst l; simp [slotDelta]
    · simp [slotDelta,hh]
  rw [h,slotConvolution_add_left]
  simp only [Pi.add_apply]
  rw [slotConvolution_delta_topEven tau kap j (r-a j) b l k hl he hk]

theorem slotConvolution_comm {n m:ℕ} (tau kap:ℝ) (a:Fin n→ℝ) (b:Fin m→ℝ)
    (k:Fin (n+m)) :
    slotConvolution tau kap a b k=
      slotConvolution tau kap b a ⟨k.val,by omega⟩ := by
  unfold slotConvolution
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  exact slotPairCoeff_comm _ _ _ _ _ _ _

#print axioms slotConvolution_update_left_above
#print axioms slotConvolution_update_left_topEven
#print axioms slotConvolution_comm
end
end ChapterSixVolume
