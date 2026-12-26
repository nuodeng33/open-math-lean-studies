import GeneralQuadratic
namespace MF01.General
open Polynomial
noncomputable section

def reduction (N : ℕ → P) (k : ℕ) (W : P) : P := W - C (W.coeff 0) - ∑ j ∈ Finset.range (k+2), C (W.coeff (2^j))*N j

def third (N : ℕ→P) (k : ℕ) : P →ₗ[ℝ] ℝ := lcoeff ℝ 3 - ∑ j ∈ Finset.range (k+2), (N j).coeff 3 • lcoeff ℝ (2^j)

lemma third_apply (N : ℕ→P) (k : ℕ) (W : P) : third N k W = (reduction N k W).coeff 3 := by
  unfold third reduction
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, lcoeff_apply, smul_eq_mul, coeff_sub, coeff_C, Nat.reduceEqDiff, ite_false,sub_zero, finsetSum_coeff,coeff_C_mul]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

/-- The GENERAL reduction at degrees d+1 and d+2 only uses the top
basis N_(i-2). Here k=i-3 and d=2^k. -/
theorem high_reduction (N : ℕ→P) (k : ℕ) (hdegree : ∀ j ≤ k, (N j).natDegree = 2^j)
    (W : P) {h : ℕ} (hh : 2^k < h) :
    (reduction N k W).coeff h = highCoord (2^k) (N (k+1)) h W := by
  unfold reduction highCoord
  rw [Finset.sum_range_succ]
  simp only [coeff_sub, coeff_add, finsetSum_coeff, coeff_C_mul]
  have hn : (∑ j ∈ Finset.range (k+1), W.coeff (2^j)*(N j).coeff h) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj' : j ≤ k := by simpa using hj
    have hz : (N j).coeff h=0 := coeff_eq_zero_of_natDegree_lt (by rw [hdegree j hj']; exact (Nat.pow_le_pow_right (by decide) hj').trans_lt hh)
    rw [hz,mul_zero]
  rw [hn]
  have hc : (C (W.coeff 0)).coeff h=0 := coeff_eq_zero_of_natDegree_lt (by simp; have := Nat.two_pow_pos k; omega)
  rw [hc,sub_zero,zero_add,pow_succ,mul_comm (2^k) 2]

lemma pow_two_ne_three (j : ℕ) : (2:ℕ)^j ≠ 3 := by
  intro h
  by_cases hj : j ≤ 1
  · interval_cases j <;> norm_num at h
  · have H := Nat.pow_le_pow_right (n:=2) (by decide) (show 2≤j by omega)
    norm_num at H
    omega

lemma third_X3 (N : ℕ→P) (k : ℕ) : third N k (X^3) = 1 := by
  rw [third_apply]
  unfold reduction
  simp only [coeff_sub,coeff_X_pow,coeff_C, Nat.reduceEqDiff,ite_false,ite_true,sub_zero,finsetSum_coeff,coeff_C_mul]
  suffices (∑ j ∈ Finset.range (k+2), (if 2^j = 3 then 1 else 0)*(N j).coeff 3) = 0 by rw [this]; norm_num
  apply Finset.sum_eq_zero; intro j _
  simp [pow_two_ne_three j]

lemma third_X2 (N : ℕ→P) (k : ℕ) (hN : N 1 = X^2) : third N k (X^2) = 0 := by
  rw [third_apply]
  unfold reduction
  simp only [coeff_sub,coeff_X_pow,coeff_C,Nat.reduceEqDiff,ite_false,sub_zero,finsetSum_coeff,coeff_C_mul]
  rw [Finset.sum_eq_single 1]
  · simp [hN, coeff_X_pow]
  · intro j _ hj
    have hz : 2 ≠ (2:ℕ)^j := by
      intro h
      exact hj (Nat.pow_right_injective (by decide : 2≤2) (by simpa using h.symm : (2:ℕ)^j = (2:ℕ)^1))
    simp [Ne.symm hz]
  · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))

lemma third_X4 (N : ℕ→P) (k : ℕ) (hk : 2≤k) (hN : N 2=X^4) : third N k (X^4) = 0 := by
  rw [third_apply]
  unfold reduction
  simp only [coeff_sub,coeff_X_pow,coeff_C,Nat.reduceEqDiff,ite_false,sub_zero,finsetSum_coeff,coeff_C_mul]
  rw [Finset.sum_eq_single 2]
  · simp [hN,coeff_X_pow]
  · intro j _ hj
    have hz : 4 ≠ (2:ℕ)^j := by
      intro h
      exact hj (Nat.pow_right_injective (by decide : 2≤2) (show (2:ℕ)^j=(2:ℕ)^2 by exact h.symm))
    simp [Ne.symm hz]
  · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))

lemma third_smul (l : P→ₗ[ℝ] ℝ) (r : ℝ) (W:P) : l (C r*W) = r*l W := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

/-- At the a=0 hyperplane, the original third-coordinate polynomial restricts
on Z=0 to 2bc. Thus it is not the zero polynomial on that hyperplane. -/
theorem third_on_hyperplane (N : ℕ→P) (k : ℕ) (hk : 2≤k) (h1 : N 1=X^2) (h2 : N 2=X^4) (b c : ℝ) :
    third N k (vector (N k) 0 0 b c ^2) = 2*b*c := by
  have he : vector (N k) 0 0 b c ^2 = C (b^2)*X^4 + C (2*b*c)*X^3 + C (c^2)*X^2 := by
    unfold vector
    simp only [map_mul,map_pow,map_ofNat,map_zero,zero_mul,zero_add,add_zero]
    ring
  rw [he]
  simp only [map_add,third_smul,third_X2 N k h1,third_X4 N k hk h2,third_X3,mul_zero,mul_one,zero_add,add_zero]

/-- Third coordinate of the actual quadratic map on the three-coordinate
slice of the original §6 flag. -/
theorem third_slice (l : P→ₗ[ℝ] ℝ) (lh2 : l (X^2)=0) (lh3 : l (X^3)=1) (lh4 : l (X^4)=0) (N:P) (a b c:ℝ) :
    l (vector N 0 a b c ^2) = a^2*l (N^2)+2*a*b*l (N*X^2)+2*a*c*l (N*X)+2*b*c := by
  have he : vector N 0 a b c ^2 = C (a^2)*N^2 + C (2*a*b)*(N*X^2)+C (2*a*c)*(N*X)+C (b^2)*X^4+C (2*b*c)*X^3+C (c^2)*X^2 := by
    unfold vector
    simp only [map_mul,map_pow,map_ofNat,add_zero]
    ring
  rw [he]
  simp only [map_add,third_smul,lh2,lh3,lh4,mul_zero,mul_one,add_zero]

end
end MF01.General
