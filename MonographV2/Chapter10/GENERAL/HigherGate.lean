import RecoveredU
namespace MF01.General
open Polynomial
noncomputable section

def gateE (d:ℕ→ℕ→ℝ) (k:ℕ) : ℝ := d (k+3) (k+1)

def gateLowerD (u d:ℕ→ℕ→ℝ) (k:ℕ) : P :=
  ∑ i:Fin (k+1),C (d (k+3) i)*canonicalFlag u d i

def gateK (u d:ℕ→ℕ→ℝ) (k:ℕ) : P :=
  gateLowerD u d k-C (gateE d k)*gateU u d (k-1)

theorem gateD_split (u d:ℕ→ℕ→ℝ) (k:ℕ) :
    gateD u d k = gateLowerD u d k+C (gateE d k)*canonicalFlag u d (k+1) := by
  simp [gateD,gateLowerD,gateE,Fin.sum_univ_castSucc]

theorem gateK_mem (u d:ℕ→ℕ→ℝ) (k:ℕ) (hk:1≤k) :
    gateK u d k∈canonicalSpace u d k := by
  unfold gateK
  have h : gateU u d (k-1)∈canonicalSpace u d k := by
    have := gateU_mem u d (k-1)
    rwa [Nat.sub_add_cancel hk] at this
  exact canonicalSpace_sub (canonicalSpace_sum u d k _) (canonicalSpace_smul h _)

theorem gateK_const (u d:ℕ→ℕ→ℝ) (k:ℕ) :
    (gateK u d k).coeff 0=0 := by
  unfold gateK gateLowerD
  rw [coeff_sub,coeff_C_mul,gateU_const,mul_zero,sub_zero]
  exact canonicalSpace_constCoeff u d k _

theorem recovered_Y_U (u d:ℕ→ℕ→ℝ) (m:ℕ) (F:P) (h:topPlus u d m F)
    (k:ℕ) (hk:1≤k) (hkm:k+2≤m) :
    let Y := recoverAt m F (k+1)
    Y-C (Y.coeff 0)-canonicalFlag u d (k+1)=gateU u d (k-1) := by
  have htop := recovered_topPlus u d m F h (k+2) (by omega) hkm
  have he : recoverAt m F (k+2)=canonicalFlag u d (k+2)+
      (recoverAt m F (k+2)-canonicalFlag u d (k+2)) := by ring
  have H := canonical_descent_U u d (k-1) (recoverAt m F (k+2))
    (recoverAt m F (k+2)-canonicalFlag u d (k+2))
  have e1 : k-1+3=k+2 := by omega
  have e2 : k-1+2=k+1 := by omega
  rw [e1,e2] at H
  have hH := H he htop
  have hAdj : recoverAt m F (k+1)=squareRootRec (recoverAt m F (k+2)) (2^(k+1)) := by
    simpa using recoverAt_adjacent m (k+2) (by omega) hkm F
  dsimp only at hH
  rw [← hAdj] at hH
  exact hH

theorem gateD_in_Y_all (u d:ℕ→ℕ→ℝ) (k:ℕ) (Y:P)
    (hY:Y-C (Y.coeff 0)-canonicalFlag u d (k+1)=gateU u d (k-1)) :
    C (gateE d k)*(Y-C (Y.coeff 0))+gateK u d k=gateD u d k := by
  rw [gateD_split]
  unfold gateK
  have he : Y-C (Y.coeff 0)=canonicalFlag u d (k+1)+gateU u d (k-1) := by
    linear_combination hY
  rw [he]
  ring

theorem shifted_gate_remainder (u d:ℕ→ℕ→ℝ) (k:ℕ) (Y R:P)
    (hY:Y-C (Y.coeff 0)-canonicalFlag u d (k+1)=gateU u d (k-1))
    (hR:R+gateD u d k^2∈canonicalSpace u d (k+2)) :
    R+(C (gateE d k)*Y+gateK u d k)^2∈canonicalSpace u d (k+2) := by
  let a := gateE d k*Y.coeff 0
  have he : C (gateE d k)*Y+gateK u d k=gateD u d k+C a := by
    have H := gateD_in_Y_all u d k Y hY
    unfold a
    rw [map_mul]
    linear_combination H
  rw [he]
  have hid : R+(gateD u d k+C a)^2 = (R+gateD u d k^2)+C (2*a)*gateD u d k+C (a^2) := by
    simp only [map_pow,map_mul,C_ofNat]
    ring
  rw [hid]
  exact canonicalSpace_add (canonicalSpace_add hR (canonicalSpace_smul (canonicalSpace_mono (gateD_mem u d k)) _)) (canonicalSpace_const u d _ _)

#print axioms recovered_Y_U
#print axioms gateD_in_Y_all
#print axioms shifted_gate_remainder
end
end MF01.General
