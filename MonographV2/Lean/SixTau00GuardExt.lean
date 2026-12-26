import SixTau00OutputSound
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def sixTau00ExternalCenter (j:Fin 26):ℝ :=
  sixTau00PairReal (sixTau00Centers.getD (12+j.val) (0,1))
def sixTau00ExternalRadius (j:Fin 26):ℝ :=
  sixTau00PairReal ((sixTau00Rows.getD (12+j.val) #[]).getD j.val (0,1))

theorem sixTau00_external_shape :
    (∀ j:Fin 26,0<((sixTau00Rows.getD (12+j.val) #[]).getD j.val (0,1)).1) ∧
    (∀ j:Fin 26,∀ k:Fin 38,k.val≠j.val→((sixTau00Rows.getD (12+j.val) #[]).getD k.val (0,1)).1=0) := by
  decide +kernel

theorem sixTau00_external_radius_pos (j:Fin 26):0<sixTau00ExternalRadius j:=by
  unfold sixTau00ExternalRadius sixTau00PairReal
  apply div_pos
  · exact_mod_cast sixTau00_external_shape.1 j
  · exact_mod_cast sixTau00InputDenoms.2 ⟨12+j.val,by omega⟩ ⟨j.val,by omega⟩

theorem sixTau00_external_identity (v:Fin 38→ℝ) (j:Fin 26):
    sixTau00InputReal v (12+j.val)=
      sixTau00ExternalCenter j+sixTau00ExternalRadius j*v ⟨j.val,by omega⟩ := by
  unfold sixTau00InputReal
  rw [dite_eq_left (by omega:12+j.val<38)]
  unfold sixTau00InputModel TaylorModel.linear sixTau00ExternalCenter sixTau00ExternalRadius
  change _+ (∑ k:Fin 38, sixTau00PairReal ((sixTau00Rows.getD (12+j.val) #[]).getD k.val (0,1))*v k)=_
  rw [Finset.sum_eq_single ⟨j.val,by omega⟩]
  · intro k _ hk
    have hne:k.val≠j.val:=fun h=>hk (Fin.ext h)
    unfold sixTau00PairReal
    rw [sixTau00_external_shape.2 j k hne,Int.cast_zero,zero_div,zero_mul]
  · simp

def sixTau00TauJet : DyadicJet (Fin 38) (Fin sixTauK):=(sixTau00Input (11:Fin 38)).thaw 38 sixTauK

/-- The exact integer guard comparisons from the original first
central interval: Tlo=3220719/10^9,T1=3565014/10^9. -/
theorem sixTau00_tau_guard_check :
    -(3565014:ℤ)^3*sixTau00S < (sixTau00TauJet.c.lo-sixTau00TauJet.normA)*10^27 ∧
    (sixTau00TauJet.c.hi+sixTau00TauJet.normA)*10^27 < -(3220719:ℤ)^3*sixTau00S:=by
  decide +kernel

theorem sixTau00_tau_guard (v:Fin 38→ℝ) (hv:∀ k,|v k|≤1):
    -((3565014:ℝ)/10^9)^3 < sixTau00InputReal v 11 ∧
    sixTau00InputReal v 11 < -((3220719:ℝ)/10^9)^3 := by
  let D:=sixTau00TauJet
  let m:=sixTau00InputModel (11:Fin 38)
  have hm:D.Sound sixTau00S m:=sixTau00Input_sound _
  have hs:0<(sixTau00S:ℝ):=by exact_mod_cast sixTau00S_pos
  have hl:((D.c.lo:ℤ):ℝ)/sixTau00S≤m.c:=(div_le_iff₀ hs).mpr (by simpa [mul_comm] using hm.1.1)
  have hh:m.c≤((D.c.hi:ℤ):ℝ)/sixTau00S:=(le_div_iff₀ hs).mpr (by simpa [mul_comm] using hm.1.2)
  have ha:=DyadicJet.normA_sound sixTau00S_pos hm
  have hab:=m.abs_linear v hv
  have hinput:sixTau00InputReal v 11=m.c+m.linear v:=rfl
  have h1: -((3565014:ℝ)/10^9)^3 < ((D.c.lo:ℝ)-(D.normA:ℝ))/sixTau00S:=by
    apply (lt_div_iff₀ hs).2
    have hq:-(3565014:ℝ)^3*(sixTau00S:ℝ)<((D.c.lo:ℝ)-(D.normA:ℝ))*10^27:=by
      exact_mod_cast sixTau00_tau_guard_check.1
    norm_num [div_pow] at hq ⊢
    linarith
  have h2: ((D.c.hi:ℝ)+(D.normA:ℝ))/sixTau00S < -((3220719:ℝ)/10^9)^3:=by
    apply (div_lt_iff₀ hs).2
    have hq:((D.c.hi:ℝ)+(D.normA:ℝ))*10^27< -(3220719:ℝ)^3*(sixTau00S:ℝ):=by
      exact_mod_cast sixTau00_tau_guard_check.2
    norm_num [div_pow] at hq ⊢
    linarith
  rw [hinput]
  rw [sub_div] at h1
  rw [add_div] at h2
  constructor
  · linarith [neg_abs_le (m.linear v)]
  · linarith [le_abs_self (m.linear v)]

#print axioms sixTau00_external_identity
#print axioms sixTau00_tau_guard
end
end ChapterSixVolume
