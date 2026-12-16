import ParityNearTrapQuadratic
import ParitySameNearPhysical

/-! Genuine two-periodic near-band masks admit a zero-volume local trap
in both orders. Together with the existing far test, this disposes of every
strictly two-periodic low-energy visible one-tie tail at small fixed steps. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open MAIS.Cone Matrix Set Filter MeasureTheory Finset Mixed
open scoped Matrix Topology
attribute [local irreducible] live
attribute [local instance] netHaar
set_option maxRecDepth 4096

theorem actual_near_twoFlat_trap {η : ℝ} {S : State} {t : Site}
    (he : 0 < η) (he' : η ≤ nearSpectralStep) (hs : a S=0)
    (ht : g (u S) t=0) (hb : balanced (u S))
    (htop : ∃ i : Site, c i=L ∧ 0<g (u S) i)
    (hq : 0 < limitQ η (u S)-1) (hq' : limitQ η (u S)-1 < 1)
    (hnear : (2-limitQ η (u S))^2 ≤ 16000000*η^2)
    {M N : Finset Site}
    (hMN : M=live L (u S) ∧ N=insert t (live L (u S)) ∨
      M=insert t (live L (u S)) ∧ N=live L (u S)) :
    LocalTrap parityVol (twoFlat η (M,N)) (coords 1 S) := by
  obtain ⟨e,α,β,γ,r,hON,hM,hN,hr,hr0,hrunique,hrsimple,hrsign⟩ :=
    actual_near_spectrum he he' ht hb htop hq hq' hnear M N hMN
  let q := limitQ η (u S)-1
  let x := η*α
  let y := η*β
  let z := η*γ
  let A := alternatingJac3 q x y z
  let s := pencilTrace q x y-r
  let d := pencilMinor q x y z-r*s
  let W := (Fin 3 → ℝ)
  let B : W →L[ℝ] W := A.toLin'.toContinuousLinearMap
  have Bapply (v : W) : B v=A *ᵥ v := rfl
  obtain ⟨hfac,_⟩ := pencil_residual_quad hr0
  obtain ⟨hk,hRoots⟩ := residual_root_confinement hfac hrunique hrsign hrsimple
  have hmat : (A-r • 1)*(A^2-s • A+d • 1)=0 := actual_pencil_algebra hr0
  have hEq (v : W) : B (quadEnd B s d v)=r • quadEnd B s d v := by
    have hv := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M *ᵥ v) hmat
    generalize hT : A^2-s • A+d • 1 = T at hv
    change ((A-r • 1)*T) *ᵥ v = (0:Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v at hv
    rw [zero_mulVec,←mulVec_mulVec,sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] at hv
    have hT' : T *ᵥ v = quadEnd B s d v := by
      rw [←hT,quadEnd_apply]
      simp [Bapply,pow_two,←mulVec_mulVec,add_mulVec,sub_mulVec,smul_mulVec]
    rw [hT',←Bapply] at hv
    exact hv
  have hEig : ∃ v : W, v ≠ 0 ∧ B v=r • v := by
    obtain ⟨v,hv,hv0⟩ := exists_mulVec_eq_zero_iff.mpr hr0
    rw [sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] at hv0
    exact ⟨v,hv,hv0⟩
  let X := cubicSplit hk.ne' hEq hEig
  have hAd : Frozen.Admits M (u S) ∧ Frozen.Admits N (u S) := by
    rcases hMN with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨admits_live _,admits_insert_tie ht⟩
    · exact ⟨admits_insert_tie ht,admits_live _⟩
  let P := (coords 1).symm.trans (stateChart e hON)
  haveI : parityVol.IsAddHaarMeasure := (coords 1).isAddHaarMeasure_map (volume : Measure State)
  have hF := twoFlat_deriv (M:=(M,N)) (Frozen.admits_fixed (η:=η) hs hAd.1 hb)
  have hfix : twoFlat η (M,N) (coords 1 S)=coords 1 S := by
    simp [twoFlat,Frozen.flat,Frozen.admits_fixed (η:=η) hs hAd.1 hb,Frozen.admits_fixed (η:=η) hs hAd.2 hb]
  apply trap_split_smooth parityVol hF hfix hr X P _ hRoots
  intro Z
  obtain ⟨V,rfl⟩ := (stateChart e hON).surjective Z
  change stateChart e hON ((coords 1).symm (coords 1
    (Frozen.D η N S (Frozen.D η M S ((stateChart e hON).symm ((stateChart e hON) V)))))) =
      (((stateChart e hON) V).1,A *ᵥ ((stateChart e hON) V).2)
  rw [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]
  exact compatible_joint_form (η:=η) hs hAd.1 hAd.2 hON hM hN V

theorem ae_no_unique_phase_masks {η : ℝ} (he : 0<η) (he' : η ≤ nearSpectralStep) :
    ∀ᵐ S : State ∂volume, ∀ U, VisibleEnd η S U → energy (unpack S) ≤ 47/η →
      ∀ t : Site, g U t = 0 → ¬ PhaseSingleMasks (fun n => Z η n S) U t := by
  filter_upwards [no_two_periodic_of_trap η] with S havoid U hv hE t ht hphase
  let W : State := fun _ => (0,U)
  obtain ⟨_,_,_,ha,hu⟩ := hv.1
  have hW : Tendsto (fun n => Z η n S) atTop (𝓝 W) := by
    apply tendsto_pi_nhds.mpr
    intro j
    rw [Subsingleton.elim j (0:Fin 1)]
    exact ha.prodMk_nhds hu
  have htop := hv.2.2.2.2.2.2.2.2 hE
  have hu0 : U ≠ 0 := by
    intro hz
    obtain ⟨i,_,hi⟩ := htop
    simp [hz,g,gate] at hi
  have hq : 0 < limitQ η U-1 := by
    have hpos : 0 < 1/((256:ℝ)*L^2) := by norm_num [L]
    exact hpos.trans hv.2.2.2.2.2.1
  have hq' : limitQ η U-1 < 1 := hv.2.2.2.2.2.2.1
  have hbal : balanced U := hv.2.2.1
  obtain ⟨h0,h1,h01,h10⟩ := independent_live_insert ht htop
  have hM : Frozen.Admits (live L U) (u W) := admits_live U
  have hN : Frozen.Admits (insert t (live L U)) (u W) := admits_insert_tie ht
  have hs : a W=0 := rfl
  apply havoid W hW
  by_cases hnear : (2-limitQ η U)^2 ≤ 16000000*η^2
  · rcases hphase with H|H
    · exact ⟨(live L U,insert t (live L U)),H,
        actual_near_twoFlat_trap he he' hs ht hbal htop hq hq' hnear (Or.inl ⟨rfl,rfl⟩)⟩
    · exact ⟨(insert t (live L U),live L U),H,
        actual_near_twoFlat_trap he he' hs ht hbal htop hq hq' hnear (Or.inr ⟨rfl,rfl⟩)⟩
  · rcases hphase with H|H
    · exact ⟨(live L U,insert t (live L U)),H,
        physical_trap_of_independent he hs hM hN hbal hu0 h0 h01 hq hq' (lt_of_not_ge hnear)⟩
    · exact ⟨(insert t (live L U),live L U),H,
        physical_trap_of_independent he hs hN hM hbal hu0 h1 h10 hq hq' (lt_of_not_ge hnear)⟩

/-- The only surviving same-sign candidate is an actual near-band tail
whose masks do not stabilize on both readout parities. -/
theorem ae_same_requires_near_nonperiodic {η : ℝ} (he : 0<η)
    (he' : η ≤ nearSpectralStep) (heA : η≤ηA) :
    ∀ᵐ S : State ∂volume, ∀ U, VisibleEnd η S U → energy (unpack S) ≤ 47/η →
      ∀ t : Site, g U t=0 → (∀ j, j≠t → g U j≠0) →
      ((0<normal (live L U) t ∧ 0<normal (insert t (live L U)) t) ∨
        (normal (live L U) t<0 ∧ normal (insert t (live L U)) t<0)) →
      (2-limitQ η U)^2 ≤ 16000000*η^2 ∧ ¬ PhaseMasks (fun n => Z η n S) := by
  filter_upwards [ae_same_far_impossible he heA,ae_no_unique_phase_masks he he',
    no_frozen_endpoint he] with S hs hn hf U hV hE t ht hother hsg
  refine ⟨hs U hV hE t ht hother hsg,fun hp => ?_⟩
  obtain ⟨_,_,_,ha,hu⟩ := hV.1
  obtain ⟨i,_,hi⟩ := hV.2.2.2.2.2.2.2.2 hE
  exact hn U hV hE t ht (phaseSingleMasks_of_not_fixed hu ht hother (hf U ha hu ⟨i,hi⟩) hp)

#print axioms actual_near_twoFlat_trap
#print axioms ae_no_unique_phase_masks
#print axioms ae_same_requires_near_nonperiodic
end MAIS.CoinLine.Parity.SingleTail
