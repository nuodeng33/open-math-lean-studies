import SixCone00RealCalibration
import SixCone00Inverse
import SixTau00Chart
open Polynomial MultiplicationBudget Set
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

attribute [local irreducible] sixTauOps sixTauEnds sixCone00Braw sixCone00Bden

def sixCone00RowTerm (target:ℕ→ℝ) (i j:ℕ):ℝ:=
  (((sixCone00Braw.getD i #[]).getD j 0:ℤ):ℝ)/sixCone00Bden*target (sixTauEnds.getD j 0)

theorem sixCone00_row_matrix_generic (target:ℕ→ℝ) (i:Fin 12):
    (List.range 12 |>.map (sixCone00RowTerm target i.val)).sum=
      (sixCone00Breal.mulVec (fun j:Fin 12=>target (sixTauEnds.getD j.val 0))) i:=by
  rw [six_list_range_sum_fin]
  change (∑ j:Fin 12,sixCone00RowTerm target i.val j.val)=
    ∑ j:Fin 12,sixCone00Breal i j*target (sixTauEnds.getD j.val 0)
  apply Finset.sum_congr rfl
  intro j _
  simp only [sixCone00RowTerm,sixCone00Breal,sixCone00Bint,Matrix.smul_apply,
    Matrix.map_apply,smul_eq_mul,div_eq_inv_mul]

def sixCone00RadReal (i:Fin 12):ℝ:=sixTau00PairReal (sixCone00Radius.getD i.val (0,1))
theorem sixCone00Radius_pos_data:∀ i:Fin 12,
    0<(sixCone00Radius.getD i.val (0,1)).1 ∧ 0<(sixCone00Radius.getD i.val (0,1)).2:=by decide +kernel
theorem sixCone00RadReal_pos (i:Fin 12):0<sixCone00RadReal i:=by
  unfold sixCone00RadReal sixTau00PairReal
  exact div_pos (by exact_mod_cast (sixCone00Radius_pos_data i).1)
    (by exact_mod_cast (sixCone00Radius_pos_data i).2)

def sixCone00JointF (v:Fin 38→ℝ) (i:Fin 12):ℝ:=
  evalGraphReal sixTauOps (sixCone00InputReal v) (sixTauEnds.getD i.val 0)
theorem sixCone00JointF_continuous (i:Fin 12):Continuous (fun v=>sixCone00JointF v i):=by
  unfold sixCone00JointF
  exact evalGraphReal_continuous sixTauOps sixCone00InputReal
    sixCone00Input_continuous (sixTauEnds.getD i.val 0)

/-- Actual 24 cone exterior slots, excluding xi=a27*T. -/
def sixConeSlot (i:Fin 24):Fin 33:=sixTauExternalSlot (Fin.succ i)
def sixConeEll (a:Fin 33→ℝ) (c γ:ℝ) (j:Fin 26):ℝ:=
  if h:j.val<24 then a (sixConeSlot ⟨j.val,h⟩)
  else if j.val=24 then γ^2 else -c*γ^2

theorem sixConeSlot_weight (i:Fin 24):
    ((if (sixConeSlot i).val%2=0 then 16 else 14)-(sixConeSlot i).val/2)=
      sixConeWeights.getD i.val 0:=by fin_cases i <;> decide +kernel

theorem sixConeEll_slot (a:Fin 33→ℝ) (c γ:ℝ) (i:Fin 24):
    sixConeEll a c γ (Fin.castLE (by decide:24≤26) i)=a (sixConeSlot i):=by
  simp [sixConeEll]
theorem sixConeEll_tau (a:Fin 33→ℝ) (c γ:ℝ):sixConeEll a c γ 24=γ^2:=by norm_num [sixConeEll]
theorem sixConeEll_kap (a:Fin 33→ℝ) (c γ:ℝ):sixConeEll a c γ 25= -c*γ^2:=by norm_num [sixConeEll]

/-- Actual original Ω-dominant cone conditional circuit construction.
The only numeric premise is the original signed row-radius certificate.
The cone-domain premise is exactly the original L_j/eta condition. -/
theorem sixCone00_chart_computes (a:Fin 33→ℝ) (c γ:ℝ)
    (h32:a 32=1) (h31:a 31=0) (h30:a 30=0) (h29:a 29=1)
    (hΩ:a 27≠0)
    (hTarget:∀ j:Fin 26,|sixConeEll a c γ j|≤(9*|a 27|)^(sixConeWeights.getD j.val 0))
    (hrows:∀ v:Fin 38→ℝ,(∀ j,|v j|≤1)→∀ i:Fin 12,
      |(List.range 12 |>.map (sixCone00RowTerm (evalGraphReal sixTauOps
        (sixCone00InputReal v)) i.val)).sum-sixCone00RadReal i*v (Fin.natAdd 26 i)|<sixCone00RadReal i):
    Computes (inputs ℝ) 6 (decodeSlots ((X:P)^2+C c) (C γ*X) a):=by
  let ell:=sixConeEll a c γ
  let Ω:=a 27
  let req:=sixCone00ReqNormalized ell Ω
  have hreq:=sixCone00_req_continuous ell Ω
  have hreqb:∀ v:Fin 38→ℝ,(∀ j,|v j|≤1)→∀ i,|req v i|≤1:=
    sixCone00_req_bound ell Ω hΩ hTarget
  have hm:∀ v:Fin 38→ℝ,(∀ j,|v j|≤1)→∀ i:Fin 12,
      |(sixCone00Breal.mulVec (sixCone00JointF v)) i-
        sixCone00RadReal i*rightPart (m:=26) (n:=12) v i|<sixCone00RadReal i:=by
    intro v hv i
    have hh:=hrows v hv i
    rw [sixCone00_row_matrix_generic] at hh
    exact hh
  obtain ⟨v,hv,he,hz⟩:=normalized_joint_residual_root (m:=26) (n:=12)
    sixCone00Breal sixCone00Breal_injective sixCone00RadReal sixCone00RadReal_pos
    sixCone00JointF req sixCone00JointF_continuous hreq hreqb hm
  let x:=sixCone00InputReal v
  let T:=x 12/Ω
  have hξ:=sixCone00_xi_guard v hv
  have hξp:0<x 12:=by linarith [hξ.1]
  have hT:T≠0:=div_ne_zero hξp.ne' hΩ
  have hOmega:Ω*T=x 12:=by
    dsimp [T]
    rw [←mul_div_assoc,mul_div_cancel_left₀ _ (show Ω≠0 from hΩ)]
  have hroot:∀ i:Fin 12,sixTauActualResidual x i=0:=by
    intro i
    have hh:=congrFun hz i
    change evalGraphReal sixTauOps x (sixTauEnds.getD i.val 0)=0 at hh
    rw [←sixTauEnds_getD i] at hh
    exact (sixTauGraph_actual_residual _ _ (sixTau_realizes _) i).symm.trans hh
  have ht:x 11=γ^2*T^3:=by
    have hh:=sixCone00_ext_at_joint ell Ω v he (24:Fin 26)
    change x 11=ell 24*T^(sixConeWeights.getD 24 0) at hh
    rw [show sixConeWeights.getD 24 0=3 by decide +kernel,
      show ell 24=γ^2 from sixConeEll_tau a c γ] at hh
    exact hh
  have hk:x 37= -c*γ^2*T^4:=by
    have hh:=sixCone00_ext_at_joint ell Ω v he (25:Fin 26)
    change x 37=ell 25*T^(sixConeWeights.getD 25 0) at hh
    rw [show sixConeWeights.getD 25 0=4 by decide +kernel,
      show ell 25= -c*γ^2 from sixConeEll_kap a c γ] at hh
    exact hh
  have hslot (i:Fin 24):sixTauRealY x (sixConeSlot i)=sixNormSlots T a (sixConeSlot i):=by
    have jj:=sixCone00_ext_at_joint ell Ω v he (Fin.castLE (by decide:24≤26) i)
    have hindex:(sixConeExternalIndex (Fin.castLE (by decide:24≤26) i)).val=13+i.val:=by
      simp [sixConeExternalIndex,i.isLt]
    rw [hindex] at jj
    change x (13+i.val)=ell (Fin.castLE (by decide:24≤26) i)*T^(sixConeWeights.getD i.val 0) at jj
    rw [show ell (Fin.castLE (by decide:24≤26) i)=a (sixConeSlot i) from sixConeEll_slot a c γ i,
      ←sixConeSlot_weight i] at jj
    unfold sixConeSlot
    rw [sixTauRealY_external]
    have hidx:12+(Fin.succ i).val=13+i.val:=by
      simp only [Fin.val_succ]
      omega
    rw [hidx]
    exact jj
  have h27:sixTauRealY x (sixTauExternalSlot 0)=sixNormSlots T a (sixTauExternalSlot 0):=by
    rw [sixTauRealY_external]
    change x 12=Ω*T^1
    simpa using hOmega.symm
  let E:Fin 33→ℝ:=sixNormSlots T a-sixTauRealY x
  obtain ⟨hy32,hy31,hy30,hy29,_⟩:=sixTauRealY_top x
  have hE:∀ k:Fin 33,¬freeSlot k.val→E k=0:=by
    intro k hk'
    change sixNormSlots T a k-sixTauRealY x k=0
    rcases sixTauExternalSlot_cover k hk' with h|h|h|h|⟨i,h⟩
    · subst k;norm_num [sixNormSlots,h32,hy32]
    · subst k;norm_num [sixNormSlots,h31,hy31]
    · subst k;norm_num [sixNormSlots,h30,hy30]
    · subst k;norm_num [sixNormSlots,h29,hy29]
    · by_cases hi:i.val=0
      · have h0:i=0:=Fin.ext hi
        subst i
        rw [←h,←h27,sub_self]
      · let j:Fin 24:=⟨i.val-1,by omega⟩
        have hj:Fin.succ j=i:=by apply Fin.ext;change i.val-1+1=i.val;omega
        rw [←h,←hj]
        change sixNormSlots T a (sixConeSlot j)-sixTauRealY x (sixConeSlot j)=0
        rw [←hslot j,sub_self]
  have hp:=sixTau_graph_root_physical_with_free x T c γ ht hk hroot E hE
  have hsum:sixTauRealY x+E=sixNormSlots T a:=by dsimp [E];abel
  rw [hsum] at hp
  exact sixNormSlots_recover T c γ a hT h31 hp

#print axioms sixCone00_chart_computes
end
end ChapterSixVolume
