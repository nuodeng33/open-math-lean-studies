import HigherRecovery
namespace MF01.General
open Polynomial Set
noncomputable section

def canonicalSpace (u d:ℕ→ℕ→ℝ) (j:ℕ) : Set P :=
  {W | ∃ c:ℝ, ∃ a:Fin (j+1)→ℝ, W=C c+∑ i,C (a i)*canonicalFlag u d i}

theorem canonicalSpace_degree {u d:ℕ→ℕ→ℝ} {j:ℕ} {W:P} (h:W∈canonicalSpace u d j) :
    W.natDegree≤2^j := by
  obtain ⟨c,a,rfl⟩ := h
  have hsum : (∑ i:Fin (j+1),C (a i)*canonicalFlag u d i).natDegree≤2^j := by
    apply weighted_degree
    intro i
    rw [(canonicalFlag_degree_monic u d i).1]
    exact Nat.pow_le_pow_right (by decide : 2>0) (by omega)
  exact (natDegree_add_le _ _).trans (max_le (by simp) hsum)

theorem canonicalSpace_add {u d:ℕ→ℕ→ℝ} {j:ℕ} {W V:P}
    (hw:W∈canonicalSpace u d j) (hv:V∈canonicalSpace u d j) :
    W+V∈canonicalSpace u d j := by
  obtain ⟨c,a,rfl⟩ := hw
  obtain ⟨e,b,rfl⟩ := hv
  refine ⟨c+e,fun i=>a i+b i,?_⟩
  simp only [map_add,add_mul,Finset.sum_add_distrib]
  abel

theorem canonicalSpace_smul {u d:ℕ→ℕ→ℝ} {j:ℕ} {W:P}
    (hw:W∈canonicalSpace u d j) (r:ℝ) :
    C r*W∈canonicalSpace u d j := by
  obtain ⟨c,a,rfl⟩ := hw
  refine ⟨r*c,fun i=>r*a i,?_⟩
  simp only [mul_add,Finset.mul_sum,map_mul,mul_assoc]

theorem canonicalSpace_sub {u d:ℕ→ℕ→ℝ} {j:ℕ} {W V:P}
    (hw:W∈canonicalSpace u d j) (hv:V∈canonicalSpace u d j) :
    W-V∈canonicalSpace u d j := by
  simpa [sub_eq_add_neg] using canonicalSpace_add hw (canonicalSpace_smul hv (-1))

theorem canonicalSpace_top {u d:ℕ→ℕ→ℝ} {j:ℕ} :
    canonicalFlag u d j ∈ canonicalSpace u d j := by
  refine ⟨0,Pi.single (Fin.last j) 1,?_⟩
  simp only [map_zero,zero_add]
  rw [Finset.sum_eq_single (Fin.last j)]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

theorem canonicalSpace_mono {u d:ℕ→ℕ→ℝ} {j:ℕ} {W:P}
    (hw:W∈canonicalSpace u d j) : W∈canonicalSpace u d (j+1) := by
  obtain ⟨c,a,rfl⟩ := hw
  refine ⟨c,Fin.snoc a 0,?_⟩
  simp [Fin.sum_univ_castSucc]

theorem canonicalSpace_drop {u d:ℕ→ℕ→ℝ} {j:ℕ} {W:P}
    (hw:W∈canonicalSpace u d (j+1)) (hd:W.natDegree<2^(j+1)) :
    W∈canonicalSpace u d j := by
  obtain ⟨c,a,he⟩ := hw
  have htop : a (Fin.last (j+1))=0 := by
    have h := coeff_eq_zero_of_natDegree_lt hd
    rw [he,coeff_add,coeff_C,finsetSum_coeff,Finset.sum_eq_single (Fin.last (j+1))] at h
    · have H := canonicalFlag_degree_monic u d (j+1)
      have h1 : (canonicalFlag u d (j+1)).coeff (2^(j+1))=1 := by rw [← H.1,H.2.coeff_natDegree]
      simpa [coeff_C_mul,h1] using h
    · intro i _ hi
      have H := canonicalFlag_degree_monic u d i
      have hlt : i.val<j+1 := by
        have hne : i.val≠j+1 := fun e=>hi (Fin.ext e)
        omega
      have hz : (canonicalFlag u d i).coeff (2^(j+1))=0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [H.1]; exact Nat.pow_lt_pow_right (by decide : 1<2) hlt)
      simp [coeff_C_mul,hz]
    · simp
  refine ⟨c,fun i=>a i.castSucc,?_⟩
  rw [he,Fin.sum_univ_castSucc,htop]
  simp

def projection3 (N:ℕ→P) (k:ℕ) : P →ₗ[ℝ] R3 :=
  LinearMap.pi ![reducedCoeff N k (2^k+2),reducedCoeff N k (2^k+1),reducedCoeff N k 3]

theorem projection3_square (N:ℕ→P) (k:ℕ) (W:P) : projection3 N k (W^2)=phi N k W := by
  funext i
  fin_cases i <;> simp [projection3,reducedCoeff_apply,phi]

theorem reduction_basis (u d:ℕ→ℕ→ℝ) (k j:ℕ) (hj:j≤k+1) :
    reduction (canonicalFlag u d) k (canonicalFlag u d j)=0 := by
  unfold reduction
  rw [canonicalFlag_constant,map_zero,sub_zero,Finset.sum_eq_single j]
  · have H := canonicalFlag_degree_monic u d j
    rw [← H.1,H.2.coeff_natDegree,map_one,one_mul,sub_self]
  · intro i hi hne
    by_cases hj':i≤j
    · simp [canonicalFlag_pivot u d j i hj',hne]
    · have H := canonicalFlag_degree_monic u d j
      have hlt : (2:ℕ)^j<2^i := Nat.pow_lt_pow_right (by decide : 1<2) (by omega)
      have hz : (canonicalFlag u d j).coeff (2^i)=0 := coeff_eq_zero_of_natDegree_lt (by rw [H.1]; exact hlt)
      simp [hz]
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (by omega)))

theorem projection3_basis (u d:ℕ→ℕ→ℝ) (k j:ℕ) (hj:j≤k+1) :
    projection3 (canonicalFlag u d) k (canonicalFlag u d j)=0 := by
  funext i
  fin_cases i <;> simp [projection3,reducedCoeff_apply,reduction_basis u d k j hj]

theorem projection3_const (N:ℕ→P) (k:ℕ) (c:ℝ) :
    projection3 N k (C c)=0 := by
  have hr : reduction N k (C c)=0 := by
    unfold reduction
    simp only [coeff_C]
    have H : (∑ j∈Finset.range (k+2), C (if 2^j=0 then c else 0)*N j)=0 := by
      apply Finset.sum_eq_zero
      intro j _
      simp
    rw [H]
    simp
  funext i
  fin_cases i <;> simp [projection3,reducedCoeff_apply,hr]

theorem projection3_kills_space {u d:ℕ→ℕ→ℝ} {k:ℕ} {W:P}
    (hw:W∈canonicalSpace u d (k+1)) : projection3 (canonicalFlag u d) k W=0 := by
  obtain ⟨c,a,rfl⟩ := hw
  rw [map_add,projection3_const,zero_add,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [← smul_eq_C_mul,map_smul,projection3_basis u d k i (by omega),smul_zero]

#print axioms canonicalSpace_drop
#print axioms projection3_kills_space
end
end MF01.General
