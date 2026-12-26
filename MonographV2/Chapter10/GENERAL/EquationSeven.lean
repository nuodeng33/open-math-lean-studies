import CanonicalSpace
namespace MF01.General
open Polynomial
noncomputable section

/-- Original (7), including the genuine drop from S_(i−1) to S_(i−2).
Here k=i−3; degrees are exactly those in the manuscript. -/
theorem equation_seven (u d:ℕ→ℕ→ℝ) (k:ℕ) (Y F R Rprev K:P) (e:ℝ)
    (hY:Y.natDegree=2^(k+1)) (hR:R.natDegree<2^(k+2))
    (hRprev:Rprev.natDegree≤2^(k+1)) (hK:K.natDegree≤2^k)
    (hF:F∈canonicalSpace u d (k+2))
    (hW:R+(C e*Y+K)^2∈canonicalSpace u d (k+2))
    (hYeq:Y^2=F-Rprev) :
    let T := C e*K
    let W := R+C 2*Y*T-C (e^2)*Rprev+K^2
    W∈canonicalSpace u d (k+1) ∧ (R+C 2*Y*T).natDegree≤Y.natDegree := by
  dsimp only
  let T := C e*K
  let W := R+C 2*Y*T-C (e^2)*Rprev+K^2
  have hW_eq : W = R+(C e*Y+K)^2-C (e^2)*F := by
    unfold W T
    have H : F=Y^2+Rprev := by rw [hYeq]; ring
    rw [H,map_pow,show C (2:ℝ) = (2:P) from C_ofNat 2]
    ring
  have hW_space : W∈canonicalSpace u d (k+2) := by
    rw [hW_eq]
    exact canonicalSpace_sub hW (canonicalSpace_smul hF _)
  have hT : T.natDegree≤2^k := natDegree_mul_le.trans (by simpa using hK)
  have hYT : (C 2*Y*T).natDegree≤2^(k+1)+2^k :=
    natDegree_mul_le.trans (by have h := natDegree_mul_le (p:=C (2:ℝ)) (q:=Y); rw [hY] at h; simp at h; omega)
  have hRR : (C (e^2)*Rprev).natDegree≤2^(k+1) :=
    natDegree_mul_le.trans (by simpa using hRprev)
  have hKK : (K^2).natDegree≤2^(k+1) := by
    rw [natDegree_pow,pow_succ]
    omega
  have hpow0 : 0<(2:ℕ)^k := Nat.two_pow_pos _
  have hpow1 : (2:ℕ)^(k+1)=2^k*2 := pow_succ _ _
  have hpow2 : (2:ℕ)^(k+2)=2^k*4 := by rw [pow_succ,pow_succ]; omega
  have hWlt : W.natDegree<2^(k+2) := by
    unfold W
    apply (natDegree_add_le _ _).trans_lt
    apply max_lt
    · apply (natDegree_sub_le _ _).trans_lt
      apply max_lt
      · exact (natDegree_add_le _ _).trans_lt (max_lt hR (hYT.trans_lt (by omega)))
      · exact hRR.trans_lt (by omega)
    · exact hKK.trans_lt (by omega)
  have hWlow := canonicalSpace_drop hW_space hWlt
  refine ⟨hWlow,?_⟩
  have hWdeg := canonicalSpace_degree hWlow
  have heq : R+C 2*Y*T=W+C (e^2)*Rprev-K^2 := by unfold W; ring
  change (R+C 2*Y*T).natDegree≤Y.natDegree
  rw [heq,hY]
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le hWdeg hRR)) hKK)

/-- The actual A vector is −Φ(D_(i−1)) from the preceding reduction. -/
theorem actual_A (u d:ℕ→ℕ→ℝ) (k:ℕ) (Rprev Dprev:P)
    (h:Rprev+Dprev^2∈canonicalSpace u d (k+1)) :
    projection3 (canonicalFlag u d) k Rprev = -phi (canonicalFlag u d) k Dprev := by
  have H := projection3_kills_space h
  rw [map_add,projection3_square] at H
  exact eq_neg_of_add_eq_zero_left H

/-- The actual B vector is e² Φ(K), without assuming e≠0. -/
theorem actual_B (N:ℕ→P) (k:ℕ) (K:P) (e:ℝ) :
    projection3 N k ((C e*K)^2) = e^2•phi N k K := by
  rw [mul_pow,← map_pow,← smul_eq_C_mul,map_smul,projection3_square]

theorem equation_seven_projection (u d:ℕ→ℕ→ℝ) (k:ℕ) (Y R Rprev K:P) (e:ℝ) (he:e≠0)
    (h:R+C 2*Y*(C e*K)-C (e^2)*Rprev+K^2∈canonicalSpace u d (k+1)) :
    projection3 (canonicalFlag u d) k (R+C 2*Y*(C e*K)) =
      e^2•projection3 (canonicalFlag u d) k Rprev -
      (e^2)⁻¹•projection3 (canonicalFlag u d) k ((C e*K)^2) := by
  have H := projection3_kills_space h
  have hsm : projection3 (canonicalFlag u d) k (C (e^2)*Rprev)=e^2•projection3 (canonicalFlag u d) k Rprev := by rw [← smul_eq_C_mul,map_smul]
  rw [map_add,map_sub,hsm,projection3_square] at H
  rw [actual_B,smul_smul,inv_mul_cancel₀ (pow_ne_zero _ he),one_smul]
  have h' := congrArg (fun z : R3 => z + e^2•projection3 (canonicalFlag u d) k Rprev - phi (canonicalFlag u d) k K) H
  abel_nf at h' ⊢
  exact h'

#print axioms equation_seven
#print axioms actual_A
#print axioms actual_B
#print axioms equation_seven_projection
end
end MF01.General
