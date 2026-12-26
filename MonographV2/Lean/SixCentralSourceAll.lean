import SixCentralGenericChart
import SixSourceGammaDominant
open Polynomial MultiplicationBudget
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000

/-- The exact original radius of a central box's required row.
The q row is dealt with by its signed endpoints instead. -/
def sixCentralH (b:Fin 6) (j:Fin 26) : ℚ :=
  if j.val=0 then 19/3 else if j.val=25 then 17/20 else
    if h:j.val<25 then sixShiftBound (sixTauExternalSlot ⟨j.val,h⟩).val
      (sixCentralQBound b) else 0

theorem sixCentral_target_from_source (b:Fin 6) (u:ℕ→ℝ) (c γ:ℝ)
    (hg:γ≠0) (h32:u 32=1) (h31:u 31=0) (h30:u 30=16*c) (h29:u 29=γ)
    (hc:|c|≤17/20) (hΩ:|sixSourceOmega u c γ|≤19/3)
    (hq:sixCentralContains b (sixSourceQ u c γ))
    (he:∀ m:ℕ,3≤m→m≤14→|u (2*m)|≤(68/5:ℝ)^(16-m))
    (ho:∀ m:ℕ,1≤m→m≤11→|u (2*m+1)/γ|≤50*(68/5:ℝ)^(14-m)):
    (∀ j:Fin 26,j.val≠3→|sixTau00TargetExterior (sixSourceShiftSlots u c γ) c j|≤
      (sixCentralH b j:ℝ)) ∧
    sixCentralContains b (sixTau00TargetExterior (sixSourceShiftSlots u c γ) c 3) := by
  obtain ⟨_,_,_,_,hA27,hA25⟩:=six_source_top_slots u c γ h32 h31 h30 h29 hg
  have hrows:=sixCentral_shift_rows u c γ (sixCentralQBound b) hg h32 h31 h30 h29 hc hΩ
    (sixCentral_q_bound b _ hq) he ho
  constructor
  · intro j hqj
    by_cases hj0:j.val=0
    · have hj:j=0:=Fin.ext hj0
      subst j
      change |sixSourceShiftSlots u c γ 27|≤((19/3:ℚ):ℝ)
      rw [hA27]
      simpa using hΩ
    · by_cases hj25:j.val=25
      · have hj:j=25:=Fin.ext hj25
        subst j
        change |-c|≤((17/20:ℚ):ℝ)
        simpa using hc
      · have hjlt:j.val<25:=by omega
        let i:Fin 24:=⟨j.val-1,by omega⟩
        have hi:Fin.succ i=(⟨j.val,hjlt⟩:Fin 25):=Fin.ext (by dsimp [i];omega)
        unfold sixTau00TargetExterior sixCentralH
        rw [dite_eq_left hjlt,ite_eq_right hj0,ite_eq_right hj25,dite_eq_left hjlt,←hi]
        exact hrows i
  · have h : sixTau00TargetExterior (sixSourceShiftSlots u c γ) c 3=sixSourceQ u c γ :=by
      change sixSourceShiftSlots u c γ 25=sixSourceQ u c γ
      exact hA25
    rwa [h]

/-- All six original central boxes imply the complete gamma-dominant
regime, not just the first signed rectangle. The chart hypothesis is
exactly the six original certified box consumers. -/
theorem sixSource_gamma_all_charts
    (hcharts:∀ b:Fin 6,∀ (a:Fin 33→ℝ) (c γ:ℝ),
      γ^2=1→a 32=1→a 31=0→a 30=0→a 29=1→
      (∀ j:Fin 26,j.val≠3→|sixTau00TargetExterior a c j|≤(sixCentralH b j:ℝ))→
      sixCentralContains b (sixTau00TargetExterior a c 3)→
      Computes (inputs ℝ) 6 (decodeSlots ((X:P)^2+C c) (C γ*X) a))
    (x:Fin 31→ℝ) (hg:sixCenteredInput x 29≠0)
    (hdom:sixSourceMax x=|sixCenteredInput x 29|^(2/3:ℝ)):
    Computes (inputs ℝ) 6 (centeredPoly 32 x) := by
  obtain ⟨L,hL,_,_,hγ,hc,hΩ,⟨b,hq⟩,he,ho⟩:=sixSource_gamma_dominant x hg hdom
  let y:=sixNormalize x L
  let u:=sixCenteredInput y
  let c:=u 30/16
  let γ:=u 29
  let a:=sixSourceShiftSlots u c γ
  have hgn:γ≠0:=by
    intro h
    change γ^2=1 at hγ
    rw [h] at hγ
    norm_num at hγ
  have h32:u 32=1:=by norm_num [u,sixCenteredInput]
  have h31:u 31=0:=by norm_num [u,sixCenteredInput]
  have h30:u 30=16*c:=by dsimp [c];ring
  obtain ⟨ha32,ha31,ha30,ha29,_,_⟩:=six_source_top_slots u c γ h32 h31 h30 rfl hgn
  obtain ⟨hTarget,hqTarget⟩:=sixCentral_target_from_source b u c γ hgn
    h32 h31 h30 rfl hc hΩ hq he ho
  have hphys:=hcharts b a c γ hγ ha32 ha31 ha30 ha29 hTarget hqTarget
  rw [six_source_shift_reconstruct u c γ hgn,sixCenteredInput_polynomial y] at hphys
  exact sixNormalize_restore x L hL hphys

#print axioms sixCentral_target_from_source
#print axioms sixSource_gamma_all_charts
end
end ChapterSixVolume
