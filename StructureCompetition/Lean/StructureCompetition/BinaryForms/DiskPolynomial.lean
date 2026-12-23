module

public import StructureCompetition.BinaryForms.SquareRootLoss

/-! Multiplication by twice z^d clears the Laurent denominator of the angular trace. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {A : ℕ → ℂ}

def diskPolynomial (d : ℕ) (A : ℕ → ℂ) : ℂ[X] :=
  ∑ j∈Finset.range (d+1), C (2*A j)*X^(2*(d-j))

theorem disk_degree (d : ℕ) (A : ℕ → ℂ) : (diskPolynomial d A).natDegree≤2*d := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow _).trans_le (by omega))

theorem disk_value (d : ℕ) (A : ℕ → ℂ) (z : ℂ) :
    (diskPolynomial d A).eval z=∑ j∈Finset.range (d+1), 2*A j*z^(2*(d-j)) := by
  simp only [diskPolynomial,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]

theorem disk_even (d : ℕ) (A : ℕ → ℂ) (z : ℂ) :
    (diskPolynomial d A).eval (-z)=(diskPolynomial d A).eval z := by
  simp only [disk_value,pow_mul,neg_sq]

theorem FourierData.disk_center (h : FourierData d P A) :
    ‖(diskPolynomial d A).eval 0‖=topAmplitude d P := by
  rw [disk_value,Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (Nat.lt_succ_self _))]
  · rw [Nat.sub_self,mul_zero,pow_zero,mul_one,norm_mul,Complex.norm_ofNat,
      ←Nat.sub_zero d,h.reflection _ (Nat.zero_le d),Complex.norm_conj,Nat.sub_zero,h.amplitude]
  intro j hj hne
  rw [Finset.mem_range] at hj
  rw [zero_pow (by omega : 2*(d-j)≠0),mul_zero]

theorem FourierData.disk_angle (h : FourierData d P A) (t : ℝ) :
    (diskPolynomial d A).eval (cis t)=2*cis (d*t)*(traceForm d P t:ℂ) := by
  rw [disk_value,h.values,trigSum,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [←cis_mul,show ((2*(d-j):ℕ):ℝ)*t=d*t+mode d j*t by
    unfold mode
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hj']
    ring,cis_add]
  ring

end
end StructureCompetition.BinaryForms
