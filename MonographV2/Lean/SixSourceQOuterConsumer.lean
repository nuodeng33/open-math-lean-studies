import SixSourceOuterChoice
import SixCalibratedPhysical
open Polynomial MultiplicationBudget Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000

/-- Once one of the ten actual q rectangles supplies its calibrated
joint root with the original s/sign coordinates, this single theorem
performs the original six-product physical recovery for every box. -/
theorem sixSource_q_outer_from_root (x:Fin 31→ℝ) (y:ℕ→ℝ) (s:ℝ) (sig:ℤ)
    (hg:sixCenteredInput x 29≠0)
    (hdom:sixSourceMax x=Real.sqrt |sixSourceQ (sixCenteredInput x)
      (sixCenteredInput x 30/16) (sixCenteredInput x 29)|/57)
    (hs:0<s)
    (hcal:let u:=sixCenteredInput x
      let c:=u 30/16
      let γ:=u 29
      let a:=sixSourceShiftSlots u c γ
      let d:=Real.sqrt |a 25|
      let T:=sixOuterScale (a 27) d s
      a 25=(sig:ℝ)*d^2 ∧
      y 11=γ^2*T^3 ∧ y 37= -c*γ^2*T^4 ∧
      y 12=(|a 27|/d)*s ∧ y 13=(a 28/d^2)*s^2 ∧ y 15=(sig:ℝ)*s^2 ∧
      (∀ i:Fin 25,i≠0→i≠1→i≠3→
        y (12+i.val)=sixNormSlots T a (sixTauExternalSlot i)))
    (hroot:∀ i:Fin 12,sixTauActualResidual y i=0):
    Computes (inputs ℝ) 6 (centeredPoly 32 x):=by
  let u:=sixCenteredInput x
  let c:=u 30/16
  let γ:=u 29
  let a:=sixSourceShiftSlots u c γ
  let d:=Real.sqrt |a 25|
  let T:=sixOuterScale (a 27) d s
  have h32:u 32=1:=by norm_num [u,sixCenteredInput]
  have h31:u 31=0:=by norm_num [u,sixCenteredInput]
  have h30:u 30=16*c:=by dsimp [c];ring
  obtain ⟨ha32,ha31,ha30,ha29,_,_⟩:=six_source_top_slots u c γ h32 h31 h30 rfl hg
  obtain ⟨hd,_,_⟩:=sixSource_q_dominant x hg hdom
  obtain ⟨hq,h11,h37,h27,h28,h25,hrest⟩:=hcal
  obtain ⟨hT,_,hΩ,hP,hQ⟩:=sixOuter_scale_identities (a 27) (a 25) (a 28) d s sig hd hs hq
  have hslots:∀ i:Fin 25,y (12+i.val)=sixNormSlots T a (sixTauExternalSlot i):=by
    intro i
    by_cases h0:i=0
    · subst i
      rw [show sixTauExternalSlot (0:Fin 25)=27 by decide +kernel]
      norm_num [sixNormSlots]
      exact h27.trans hΩ.symm
    · by_cases h1:i=1
      · subst i
        change y 13=a 28*T^2
        exact h28.trans hP.symm
      · by_cases h3:i=3
        · subst i
          change y 15=a 25*T^2
          exact h25.trans hQ.symm
        · exact hrest i h0 h1 h3
  have h:=sixTau_calibrated_graph_computes a y T c γ hT ha32 ha31 ha30 ha29
    h11 h37 hslots hroot
  rw [six_source_shift_reconstruct u c γ hg,sixCenteredInput_polynomial x] at h
  exact h


#print axioms sixSource_q_outer_from_root
end
end ChapterSixVolume
