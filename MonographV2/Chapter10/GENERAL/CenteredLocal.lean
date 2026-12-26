import CenteredOn
import CenteredAgree
namespace MF01.General
open Polynomial Filter Set
open scoped Topology
open MF01.FourBoundary
noncomputable section

def CenteredData.unitOutput (p:CenteredData) (m:ℕ):P := C p.lambda⁻¹*p.output m
theorem unitOutput_topPlus (p:CenteredData) (m:ℕ) (hm:1≤m) (hl:p.lambda≠0) :
    topPlus p.u p.d m (p.unitOutput m) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  unfold topPlus CenteredData.unitOutput CenteredData.output CenteredData.N
  refine ⟨p.lambda⁻¹*p.read 0,fun i=>p.lambda⁻¹*p.read (i.val+1),?_⟩
  rw [mul_add,mul_add, ← mul_assoc,← map_mul,inv_mul_cancel₀ hl,map_one,one_mul,← map_mul,Finset.mul_sum]
  simp only [←mul_assoc,←map_mul]
  abel

def rebuiltData (p:CenteredData) (m:ℕ) (a lam:ℝ) (F:P) (D:ℕ→P):CenteredData where
  a:=a
  b:=p.b
  lambda:=lam
  c:=p.c
  u:=uTable F m
  d:=fun j i=>if 3≤j ∧ j≤m then dTable D j i else p.d j i
  read:=fun i=>lam*(F.coeff (if i=0 then 0 else 2^(i-1)))
  pad:=p.pad

theorem rebuiltData_base (p:CenteredData) (m:ℕ) (hm:1≤m) (hl:p.lambda≠0) (D:ℕ→P)
    (hD:∀ k,k+3≤m → D (k+3)=gateD p.u p.d k) :
    CenteredAgree m (rebuiltData p m p.a p.lambda (p.unitOutput m) D) p := by
  have hf:=unitOutput_topPlus p m hm hl
  refine ⟨rfl,rfl,rfl,fun _ _=>rfl,?_,?_,?_,fun _ _ _ _ _=>rfl⟩
  · intro j hj hjm i hi
    obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hj
    rw [add_comm 3 k]
    exact uTable_exact p.u p.d m (p.unitOutput m) hf k i (by omega) (by omega)
  · intro j hj hjm i hi
    obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hj
    rw [add_comm 3 k]
    simp only [rebuiltData,show 3≤k+3 by omega,show k+3≤m by omega,true_and,ite_true,dTable,hD k (by omega)]
    exact gateD_coeff p.u p.d k i (by omega)
  · intro i hi
    simp only [rebuiltData,CenteredData.unitOutput,coeff_C_mul,←mul_assoc,mul_inv_cancel₀ hl,one_mul]
    by_cases h:i=0
    · subst i
      unfold CenteredData.output
      simp only [coeff_add,coeff_C_mul,finsetSum_coeff]
      simp [p.N_constant]
    · have hi':i-1<m:=by omega
      change (p.output m).coeff (if i=0 then 0 else 2^(i-1))=p.read i
      rw [ite_eq_right h,CenteredData.output,coeff_add,coeff_add,coeff_C_mul,p.N_pivot,ite_eq_right (by omega : i-1≠m),mul_zero,coeff_C]
      simp only [(Nat.two_pow_pos (i-1)).ne',ite_false,add_zero,zero_add]
      rw [finsetSum_coeff]
      simp only [coeff_C_mul]
      rw [Finset.sum_eq_single (⟨i-1,hi'⟩:Fin m)]
      · rw [p.N_pivot,ite_eq_left rfl,mul_one]
        simp [show i-1+1=i by omega]
      · intro j _ hj
        rw [p.N_pivot,ite_eq_right (fun hh=>hj (Fin.ext hh.symm)),mul_zero]
      · simp

theorem rebuiltData_output (p:CenteredData) (m:ℕ) (hm:1≤m) (a lam:ℝ) (F:P) (D:ℕ→P)
    (u d:ℕ→ℕ→ℝ) (hf:topPlus u d m F)
    (hmem:∀ k,k+3≤m → D (k+3)∈canonicalSpace u d (k+1))
    (h0:∀ k,k+3≤m → (D (k+3)).coeff 0=0)
    (hR:∀ k,k+3≤m → recoverAt m F (k+3)-(recoverAt m F (k+2))^2+(D (k+3))^2∈canonicalSpace u d (k+2)) :
    (rebuiltData p m a lam F D).output m=C lam*F := by
  let R:=rebuiltData p m a lam F D
  have hN (j:ℕ) (hj:j≤m):R.N j=canonicalFlag u d j := by
    have H:=table_reconstructed_flags u d m F hf D hmem h0 hR j hj
    rw [← H]
    apply canonicalFlag_active_congr _ _ _ _ m (fun _ _ _ _=>rfl) ?_ j hj
    intro k i hk hi
    simp [R,rebuiltData,show 3≤k+3 by omega,hk]
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  have H:=canonicalSpace_expand_exact u d n (F-canonicalFlag u d (n+1)) hf
  have htop (i:Fin (n+1)) : (F-canonicalFlag u d (n+1)).coeff (2^i.val)=F.coeff (2^i.val) := by
    rw [coeff_sub,canonicalFlag_pivot u d (n+1) i (by omega),ite_eq_right (by omega),sub_zero]
  rw [coeff_sub,canonicalFlag_constant,sub_zero] at H
  have Hsum : (∑ i:Fin (n+1),C ((F-canonicalFlag u d (n+1)).coeff (2^i.val))*canonicalFlag u d i)=
      ∑ i:Fin (n+1),C (F.coeff (2^i.val))*canonicalFlag u d i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [htop]
  rw [Hsum] at H
  have H':F=canonicalFlag u d (n+1)+C (F.coeff 0)+∑ i:Fin (n+1),C (F.coeff (2^i.val))*canonicalFlag u d i := by
    linear_combination H
  change R.output (n+1)=_
  unfold CenteredData.output
  rw [hN _ le_rfl]
  have hs:(∑ i:Fin (n+1),C (R.read (i.val+1))*R.N i)=
      ∑ i:Fin (n+1),C (lam*F.coeff (2^i.val))*canonicalFlag u d i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hN i i.isLt.le]
    simp [R,rebuiltData]
  rw [hs]
  change C lam*canonicalFlag u d (n+1)+C (lam*F.coeff 0)+_ = _
  calc
    _ = C lam*(canonicalFlag u d (n+1)+C (F.coeff 0)+∑ i:Fin (n+1),C (F.coeff (2^i.val))*canonicalFlag u d i) := by
      rw [mul_add,mul_add,Finset.mul_sum,←map_mul]
      simp only [←mul_assoc,←map_mul]
    _ = _ := congrArg (fun Pq:P=>C lam*Pq) H'.symm
#print axioms unitOutput_topPlus
#print axioms rebuiltData_base
#print axioms rebuiltData_output
end
end MF01.General
