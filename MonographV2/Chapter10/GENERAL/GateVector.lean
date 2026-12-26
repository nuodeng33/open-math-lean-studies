import ActualGoodGuard
namespace MF01.General
open Polynomial Set
noncomputable section
theorem gate_vector_sum (u d:ℕ→ℕ→ℝ) (k:ℕ) (hk:2≤k) (c:ℕ→ℝ) :
    (∑ i:Fin (k+1), C (c i)*canonicalFlag u d i)=
      vector (canonicalFlag u d k) (lowerPart u d k c) (c k) (c 1) (c 0) := by
  rw [Fin.sum_univ_eq_sum_range (fun j=>C (c j)*canonicalFlag u d j)]
  have hset:Finset.range (k+1) = ({0,1,k}:Finset ℕ)∪Finset.Icc 2 (k-1) := by
    ext i
    simp only [Finset.mem_range,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Icc]
    omega
  have hd:Disjoint ({0,1,k}:Finset ℕ) (Finset.Icc 2 (k-1)) := by
    apply Finset.disjoint_left.mpr
    intro i h hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    simp only [Finset.mem_Icc] at hi
    omega
  rw [hset,Finset.sum_union hd]
  simp [Finset.sum_insert,show 0≠k by omega,show 1≠k by omega,canonicalFlag,vector,lowerPart]
  abel

theorem gateD_vector (u d:ℕ→ℕ→ℝ) (k:ℕ) (hk:2≤k) :
    gateD u d (k-1)=
      vector (canonicalFlag u d k) (lowerPart u d k (d (k+2))) (d (k+2) k) (d (k+2) 1) (d (k+2) 0) := by
  unfold gateD
  have h1:k-1+3=k+2:=by omega
  have h2:k-1+2=k+1:=by omega
  rw [h1,h2]
  exact gate_vector_sum u d k hk (d (k+2))
set_option maxHeartbeats 800000 in
theorem gateK_vector (u d:ℕ→ℕ→ℝ) (k:ℕ) (hk:2≤k) :
    let c:=fun j=>d (k+3) j-gateE d k*u (k+2) j
    gateK u d k=vector (canonicalFlag u d k) (lowerPart u d k c) (c k) (c 1) (c 0) := by
  dsimp only
  unfold gateK gateLowerD gateU
  have h1:k-1+3=k+2:=by omega
  have h2:k-1+2=k+1:=by omega
  rw [h1,h2,Finset.mul_sum,←Finset.sum_sub_distrib]
  have he : (∑ i:Fin (k+1), (C (d (k+3) i)*canonicalFlag u d i-
        C (gateE d k)*(C (u (k+2) i)*canonicalFlag u d i))) =
      ∑ i:Fin (k+1),C (d (k+3) i-gateE d k*u (k+2) i)*canonicalFlag u d i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sub,map_mul]
    ring
  rw [he]
  exact gate_vector_sum u d k hk (fun j=>d (k+3) j-gateE d k*u (k+2) j)
theorem lowerPart_congr (u d u' d':ℕ→ℕ→ℝ) (k:ℕ) (c c':ℕ→ℝ)
    (hN:∀ j≤k+1,canonicalFlag u d j=canonicalFlag u' d' j)
    (hc:∀ j,2≤j→j≤k-1→c j=c' j) :
    lowerPart u d k c=lowerPart u' d' k c' := by
  unfold lowerPart
  apply Finset.sum_congr rfl
  intro j hj
  have H:=Finset.mem_Icc.mp hj
  rw [hN j (by omega),hc j H.1 H.2]
theorem phi_flags_congr (u d u' d':ℕ→ℕ→ℝ) (k:ℕ) (W:P)
    (hN:∀ j≤k+1,canonicalFlag u d j=canonicalFlag u' d' j):
    phi (canonicalFlag u d) k W=phi (canonicalFlag u' d') k W := by
  have h:=projection3_congr (canonicalFlag u d) (canonicalFlag u' d') k (W^2) hN
  simpa only [projection3_square] using h
#print axioms gateD_vector
#print axioms gateK_vector
#print axioms phi_flags_congr
end
end MF01.General
