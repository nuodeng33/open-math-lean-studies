import SixTauRootPhysicalFree
import SixTau00Required
import SixTau00JointRoot
import SixPhysicalScale
import SixTau00RunBound
open Polynomial MultiplicationBudget Set
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def sixTauExternalSlots : Array (Fin 33):=#[27,28,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,3]
def sixTauExternalSlot (i:Fin 25):Fin 33:=sixTauExternalSlots[i.val]!

theorem sixTauRecord_Y_order:
    sixTauRecord.Y=#[0,0,0,Matched.input sixTauOps 36,0,Matched.input sixTauOps 35,Matched.input sixTauOps 34,Matched.input sixTauOps 33,Matched.input sixTauOps 32,Matched.input sixTauOps 31,Matched.input sixTauOps 30,Matched.input sixTauOps 29,Matched.input sixTauOps 28,Matched.input sixTauOps 27,Matched.input sixTauOps 26,Matched.input sixTauOps 25,Matched.input sixTauOps 24,Matched.input sixTauOps 23,Matched.input sixTauOps 22,Matched.input sixTauOps 21,Matched.input sixTauOps 20,Matched.input sixTauOps 19,Matched.input sixTauOps 18,Matched.input sixTauOps 17,Matched.input sixTauOps 16,Matched.input sixTauOps 15,Matched.input sixTauOps 14,Matched.input sixTauOps 12,Matched.input sixTauOps 13,1,0,0,1]:=by
  rfl

theorem sixTauRealY_external (x:ℕ→ℝ) (i:Fin 25):
    sixTauRealY x (sixTauExternalSlot i)=x (12+i.val):=by
  unfold sixTauRealY
  rw [sixTauRecord_Y_order]
  fin_cases i <;>
    norm_num [sixTauExternalSlot,sixTauExternalSlots,meaningVec,Array.getElem!_eq_getD,
      Array.getD_eq_getD_getElem?]

theorem sixTauExternalSlot_cover :
    ∀ k:Fin 33,¬freeSlot k.val→k=32∨k=31∨k=30∨k=29∨∃ i:Fin 25,sixTauExternalSlot i=k:=by
  unfold freeSlot
  decide +kernel

theorem sixTauExternal_weight (i:Fin 25):
    ((if (sixTauExternalSlot i).val%2=0 then 16 else 14)-(sixTauExternalSlot i).val/2)=
      sixTau00ExtWeight (Fin.castLE (by decide:25≤26) i):=by
  fin_cases i <;> decide +kernel

/-- Original normalized shifted polynomial exterior chart; the final
entry is the actual translated product parameter -c for |gamma|=1. -/
def sixTau00TargetExterior (a:Fin 33→ℝ) (c:ℝ) (i:Fin 26):ℝ:=
  if h:i.val<25 then a (sixTauExternalSlot ⟨i.val,h⟩) else -c

theorem sixTau00TargetExterior_slot (a:Fin 33→ℝ) (c:ℝ) (i:Fin 25):
    sixTau00TargetExterior a c (Fin.castLE (by decide:25≤26) i)=a (sixTauExternalSlot i):=by
  simp [sixTau00TargetExterior]

theorem sixTau00TargetExterior_kap (a:Fin 33→ℝ) (c:ℝ):
    sixTau00TargetExterior a c 25=-c:=by
  norm_num [sixTau00TargetExterior]

/-- Exact readback of the original required exterior, not a separate
free choice of the 26 input intervals. -/
theorem sixTau00_exterior_at_joint (ell:Fin 26→ℝ) (v:Fin 38→ℝ)
    (he:sixTauExtPart v=sixTau00Req ell v) (i:Fin 26):
    sixTau00InputReal v (12+i.val)=ell i*(sixTau00Tscale v)^sixTau00ExtWeight i:=by
  have hh:=congrFun he i
  change v ⟨i.val,by omega⟩=sixTau00Req ell v i at hh
  rw [sixTau00_external_identity,hh]
  unfold sixTau00Req sixTau00ReqRaw
  have hr:=sixTau00_external_radius_pos i
  (field_simp [hr.ne']; ring)

/-- Actual first central box original polynomial consumer. The only
numerical premise is the concrete interval residual certificate, and the
target premises are precisely the original normalized shifted chart
inequalities. All four unrestricted free coefficients are recovered. -/
theorem sixTau00_chart_computes (a:Fin 33→ℝ) (c γ:ℝ)
    (hg:γ^2=1) (h32:a 32=1) (h31:a 31=0) (h30:a 30=0) (h29:a 29=1)
    (hTarget:sixTau00TargetAllowed (sixTau00TargetExterior a c))
    (hrows:∀ v:Fin 38→ℝ,(∀ j,|v j|≤1)→∀ i:Fin 12,
      |(List.range 12 |>.map (sixTau00RowTerm (evalGraphReal sixTauOps
        (sixTau00InputReal v)) i.val)).sum-sixTau00RadReal i*v (Fin.natAdd 26 i)|<sixTau00RadReal i):
    Computes (inputs ℝ) 6 (decodeSlots ((X:P)^2+C c) (C γ*X) a):=by
  let ell:=sixTau00TargetExterior a c
  obtain ⟨v,hv,he,hroot⟩:=sixTau00_joint_root_from_rows (sixTau00Req ell)
    (sixTau00_req_continuous ell) (sixTau00_req_bound ell hTarget) hrows
  let R:=sixTau00Tscale v
  let x:=sixTau00InputReal v
  have hsc:=sixTau00_scale_guard v hv
  have hR:R≠0:=ne_of_lt hsc.1
  have ht:x 11=γ^2*R^3:=by rw [hg,one_mul];exact hsc.2.1.symm
  have hk:x 37= -c*γ^2*R^4:=by
    have h:=sixTau00_exterior_at_joint ell v he (25:Fin 26)
    change x 37=ell 25*R^sixTau00ExtWeight 25 at h
    rw [show sixTau00ExtWeight (25:Fin 26)=4 by decide +kernel,
      show ell 25= -c from sixTau00TargetExterior_kap _ _] at h
    simpa [hg] using h
  have hslot (i:Fin 25):sixTauRealY x (sixTauExternalSlot i)=
      sixNormSlots R a (sixTauExternalSlot i):=by
    rw [sixTauRealY_external]
    have h:=sixTau00_exterior_at_joint ell v he (Fin.castLE (by decide:25≤26) i)
    change x (12+i.val)=ell (Fin.castLE (by decide:25≤26) i)*
      R^sixTau00ExtWeight (Fin.castLE (by decide:25≤26) i) at h
    rw [show ell (Fin.castLE (by decide:25≤26) i)=a (sixTauExternalSlot i) from
      sixTau00TargetExterior_slot _ _ _,←sixTauExternal_weight i] at h
    exact h
  let E:Fin 33→ℝ:=sixNormSlots R a-sixTauRealY x
  obtain ⟨hy32,hy31,hy30,hy29,_⟩:=sixTauRealY_top x
  have hE:∀ k:Fin 33,¬freeSlot k.val→E k=0:=by
    intro k hk
    change sixNormSlots R a k-sixTauRealY x k=0
    rcases sixTauExternalSlot_cover k hk with h|h|h|h|⟨i,h⟩
    · subst k; norm_num [sixNormSlots,h32,hy32]
    · subst k; norm_num [sixNormSlots,h31,hy31]
    · subst k; norm_num [sixNormSlots,h30,hy30]
    · subst k; norm_num [sixNormSlots,h29,hy29]
    · rw [←h,←hslot i,sub_self]
  have hphys:=sixTau_graph_root_physical_with_free x R c γ ht hk hroot E hE
  have hsum:sixTauRealY x+E=sixNormSlots R a:=by dsimp [E]; abel
  rw [hsum] at hphys
  exact sixNormSlots_recover R c γ a hR h31 hphys

#print axioms sixTauRealY_external
#print axioms sixTau00_chart_computes
end
end ChapterSixVolume
