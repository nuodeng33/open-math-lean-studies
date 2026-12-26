import SixSourceExteriorBounds
import SixOriginalBoxDomains
open Polynomial MultiplicationBudget Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000

/-- The actual Omega-dominant source satisfies the original cone
inequalities row by row, including the real gamma and shifted product
coefficient. This is exactly M≤9|Omega|. -/
theorem sixSource_omega_dominant (x:Fin 31→ℝ) (hg:sixCenteredInput x 29≠0)
    (hdom:sixSourceMax x=|sixSourceOmega (sixCenteredInput x)
      (sixCenteredInput x 30/16) (sixCenteredInput x 29)|/(19/3)):
    let u:=sixCenteredInput x
    let c:=u 30/16
    let γ:=u 29
    let a:=sixSourceShiftSlots u c γ
    a 27≠0 ∧
      (∀ i:Fin 24,|a (sixOuterSlot i)|≤(9*|a 27|)^sixShiftWeight (sixOuterSlot i).val) ∧
      |γ^2|≤(9*|a 27|)^3 ∧ |-c*γ^2|≤(9*|a 27|)^4:=by
  dsimp only
  let u:=sixCenteredInput x
  let c:=u 30/16
  let γ:=u 29
  let a:=sixSourceShiftSlots u c γ
  have h32:u 32=1:=by norm_num [u,sixCenteredInput]
  have h31:u 31=0:=by norm_num [u,sixCenteredInput]
  have h30:u 30=16*c:=by dsimp [c];ring
  obtain ⟨_,_,_,_,hA27,_⟩:=six_source_top_slots u c γ h32 h31 h30 rfl hg
  have hscale:57*sixSourceMax x=9*|a 27|:=by
    rw [hdom,show a 27=sixSourceOmega u c γ from hA27]
    ring
  obtain ⟨hz,_,_,_,_⟩:=sixSourceMax_bounds x hg
  have hΩ:a 27≠0:=by
    intro h
    rw [h,abs_zero,mul_zero] at hscale
    linarith
  obtain ⟨hs,hτ,hκ⟩:=sixSourceExterior_C x hg
  rw [hscale] at hs hτ hκ
  exact ⟨hΩ,hs,hτ,hκ⟩

/-- Exact q-dominant outer rectangle coordinates as in original
B-THREE-32 §2: d=sqrt|q|, a=|Omega|/d, p=P14/d², sign q. -/
theorem sixSource_q_dominant (x:Fin 31→ℝ) (hg:sixCenteredInput x 29≠0)
    (hdom:sixSourceMax x=Real.sqrt |sixSourceQ (sixCenteredInput x)
      (sixCenteredInput x 30/16) (sixCenteredInput x 29)|/57):
    let u:=sixCenteredInput x
    let c:=u 30/16
    let γ:=u 29
    let a:=sixSourceShiftSlots u c γ
    let d:=Real.sqrt |a 25|
    0<d ∧ d=57*sixSourceMax x ∧
      ∃ sig:ℤ,(sig= -1∨sig=1) ∧ a 25=(sig:ℝ)*d^2 ∧
        0≤|a 27|/d ∧ |a 27|/d≤1/9 ∧ |a 28/d^2|≤21/250 ∧
        ∃ i:Fin 10,sixOuterContains i sig (|a 27|/d) (a 28/d^2):=by
  dsimp only
  let u:=sixCenteredInput x
  let c:=u 30/16
  let γ:=u 29
  let a:=sixSourceShiftSlots u c γ
  let d:=Real.sqrt |a 25|
  have h32:u 32=1:=by norm_num [u,sixCenteredInput]
  have h31:u 31=0:=by norm_num [u,sixCenteredInput]
  have h30:u 30=16*c:=by dsimp [c];ring
  obtain ⟨_,_,_,_,hA27,hA25⟩:=six_source_top_slots u c γ h32 h31 h30 rfl hg
  have hd:d=57*sixSourceMax x:=by
    dsimp [d]
    rw [show a 25=sixSourceQ u c γ from hA25,hdom]
    ring
  obtain ⟨hz,_,hΩ,_,_⟩:=sixSourceMax_bounds x hg
  have hd0:0<d:=by rw [hd];positivity
  have hq:a 25≠0:=by
    intro h
    have h0:d=0:=by dsimp [d];rw [h,abs_zero,Real.sqrt_zero]
    linarith
  have ha0:0≤|a 27|/d:=div_nonneg (abs_nonneg _) hd0.le
  have ha1:|a 27|/d≤1/9:=by
    apply (div_le_iff₀ hd0).2
    rw [show a 27=sixSourceOmega u c γ from hA27,hd]
    exact hΩ.trans_eq (by ring)
  have hp:|a 28/d^2|≤21/250:=by
    rw [abs_div,abs_of_pos (pow_pos hd0 _)]
    apply (div_le_iff₀ (pow_pos hd0 _)).2
    rw [hd]
    exact sixSourceExterior_P14 x hg
  let sig:ℤ:=if a 25<0 then -1 else 1
  have hs:sig= -1∨sig=1:=by
    by_cases h:a 25<0
    · exact Or.inl (by simp [sig,h])
    · exact Or.inr (by simp [sig,h])
  have hsign:a 25=(sig:ℝ)*d^2:=by
    dsimp [d]
    rw [Real.sq_sqrt (abs_nonneg _)]
    by_cases h:a 25<0
    · simp [sig,h,abs_of_neg h]
    · simp [sig,h,abs_of_nonneg (le_of_not_gt h)]
  exact ⟨hd0,hd,sig,hs,hsign,ha0,ha1,hp,sixOuterRectangles_cover sig _ _ hs ha0 ha1 hp⟩

/-- Once the twelfth unknown s lies in its original interval, this
generic bound supplies every actual required exterior interval.
No sign or centered-coordinate assumption is added. -/
theorem sixOuter_required_row (ell z d T S H:ℝ) (w:ℕ)
    (hz:0≤z) (_hd:0<d) (hD:d=57*z) (hH:0≤H)
    (hs:d*|T|≤S) (hrow:|ell|≤H*z^w):
    |ell*T^w|≤H*(S/57)^w:=by
  have hsm:z*|T|≤S/57:=by
    apply (le_div_iff₀ (by norm_num:(0:ℝ)<57)).2
    calc
      _=d*|T|:=by rw [hD];ring
      _≤_:=hs
  rw [abs_mul,abs_pow]
  calc
    _≤(H*z^w)*|T|^w:=mul_le_mul_of_nonneg_right hrow (pow_nonneg (abs_nonneg _) _)
    _=H*(z*|T|)^w:=by rw [mul_pow];ring
    _≤_:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hz (abs_nonneg _)) hsm _) hH

/-- Original sign choice makes Omega*T≥0, with q and P14 inserted
directly at their true scaled values. -/
def sixOuterScale (Ω d s:ℝ):ℝ:=if 0≤Ω then s/d else -(s/d)
theorem sixOuter_scale_identities (Ω q P d s:ℝ) (sig:ℤ)
    (hd:0<d) (hs:0<s) (hq:q=(sig:ℝ)*d^2):
    let T:=sixOuterScale Ω d s
    T≠0 ∧ d*|T|=s ∧ Ω*T=(|Ω|/d)*s ∧
      P*T^2=(P/d^2)*s^2 ∧ q*T^2=(sig:ℝ)*s^2:=by
  dsimp only
  have hsd:0<s/d:=div_pos hs hd
  by_cases hΩ:0≤Ω
  · rw [sixOuterScale,ite_eq_left hΩ,abs_of_nonneg hΩ,abs_of_pos hsd]
    refine ⟨hsd.ne',?_,?_,?_,?_⟩
    · field_simp
    · ring
    · rw [div_pow];ring
    · rw [hq,div_pow];field_simp
  · rw [sixOuterScale,ite_eq_right hΩ,abs_of_neg (lt_of_not_ge hΩ),abs_neg,abs_of_pos hsd]
    refine ⟨neg_ne_zero.mpr hsd.ne',?_,?_,?_,?_⟩
    · field_simp
    · ring
    · rw [neg_sq,div_pow];ring
    · rw [hq,neg_sq,div_pow];field_simp

/-- Actual external radii of every q-dominant rectangle follow from
the original row bounds and the certified s upper bound S. The slots
25/28 are inserted directly, but the stronger displayed inequality
also holds for them; the appended H constants are exact. -/
theorem sixSource_q_required_bounds (x:Fin 31→ℝ) (hg:sixCenteredInput x 29≠0)
    (hdom:sixSourceMax x=Real.sqrt |sixSourceQ (sixCenteredInput x)
      (sixCenteredInput x 30/16) (sixCenteredInput x 29)|/57)
    (s S:ℝ) (hs:0<s) (hS:s≤S):
    let u:=sixCenteredInput x
    let c:=u 30/16
    let γ:=u 29
    let a:=sixSourceShiftSlots u c γ
    let d:=Real.sqrt |a 25|
    let T:=sixOuterScale (a 27) d s
    (∀ i:Fin 24,|a (sixOuterSlot i)*T^sixShiftWeight (sixOuterSlot i).val|≤
      (sixShiftBound (sixOuterSlot i).val (57^2):ℝ)*(S/57)^sixShiftWeight (sixOuterSlot i).val) ∧
    |γ^2*T^3|≤(S/57)^3 ∧ |-c*γ^2*T^4|≤((68/5:ℝ)/16)*(S/57)^4:=by
  dsimp only
  let u:=sixCenteredInput x
  let c:=u 30/16
  let γ:=u 29
  let a:=sixSourceShiftSlots u c γ
  let z:=sixSourceMax x
  let d:=Real.sqrt |a 25|
  let T:=sixOuterScale (a 27) d s
  obtain ⟨hd,hD,sig,_,hq,_,_,_,_⟩:=sixSource_q_dominant x hg hdom
  obtain ⟨_,hscale,_,_,_⟩:=sixOuter_scale_identities (a 27) (a 25) (a 28) d s sig hd hs hq
  have hscaleS:d*|T|≤S:=hscale.trans_le hS
  obtain ⟨hz,_,_,_,_⟩:=sixSourceMax_bounds x hg
  have hH:=sixSourceExterior_H x hg
  obtain ⟨hτ,hκ⟩:=sixSourceExterior_appended x hg
  refine ⟨?_,?_,?_⟩
  · intro i
    have hHi:(0:ℝ)≤(sixShiftBound (sixOuterSlot i).val (57^2):ℝ):=
      nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hH i)) (pow_pos hz _)
    exact sixOuter_required_row _ z d T S _ _ hz.le hd hD hHi hscaleS (hH i)
  · simpa only [one_mul] using
      sixOuter_required_row (γ^2) z d T S 1 3 hz.le hd hD (by norm_num) hscaleS (by simpa only [one_mul] using hτ)
  · exact sixOuter_required_row (-c*γ^2) z d T S ((68/5:ℝ)/16) 4
      hz.le hd hD (by norm_num) hscaleS hκ

#print axioms sixSource_q_required_bounds
#print axioms sixSource_omega_dominant
#print axioms sixSource_q_dominant
#print axioms sixOuter_required_row
#print axioms sixOuter_scale_identities
end
end ChapterSixVolume
