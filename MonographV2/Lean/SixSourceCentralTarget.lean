import SixSourceChartConsumer
import SixShiftScaleBound
open Polynomial MultiplicationBudget
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

attribute [local irreducible] sixSourceShiftEven sixSourceShiftOdd sixShiftBound

/-- The original first bounded middle interval, z=1, with exact raw
coefficient bounds. The finite slot table discharges all 26 external
calibrations; no assumed externally supplied hTarget remains. -/
theorem sixTau00_target_from_source (u:ℕ→ℝ) (c γ:ℝ) (hg:γ≠0)
    (h32:u 32=1) (h31:u 31=0) (h30:u 30=16*c) (h29:u 29=γ)
    (hc:|c|≤17/20) (hΩ:|sixSourceOmega u c γ|≤19/3)
    (hq:-3249≤sixSourceQ u c γ ∧ sixSourceQ u c γ≤-1625)
    (hEven:∀ m:ℕ,3≤m→m≤14→|u (2*m)|≤(68/5:ℝ)^(16-m))
    (hOdd:∀ m:ℕ,1≤m→m≤11→|u (2*m+1)/γ|≤50*(68/5:ℝ)^(14-m)):
    sixTau00TargetAllowed (sixTau00TargetExterior (sixSourceShiftSlots u c γ) c):=by
  obtain ⟨_,_,_,_,hA27,hA25⟩:=six_source_top_slots u c γ h32 h31 h30 h29 hg
  have hc':|c|≤(68/5:ℝ)*1/16:=by
    calc
      |c|≤17/20:=hc
      _=(68/5:ℝ)*1/16:=by norm_num
  have hqabs:|sixSourceQ u c γ|≤(3249:ℝ):=abs_le.mpr ⟨hq.1,by linarith [hq.2]⟩
  have hEvenShift : ∀ i:Fin 15, (3:ℕ)≤ i.val →
      |(sixSourceShiftEven u c).coeff i.val|≤(sixShiftBound (2*i.val) 3249:ℝ):=by
    intro i hi
    have h:=sixSourceEven_scaled_bound u c 1 3249 i (by norm_num) hc' h32 h30
      (fun m hm hm14=>by simpa using hEven m (hi.trans hm) hm14)
    simpa using h
  have hOddShift : ∀ i:Fin 12, (1:ℕ)≤ i.val →
      |(sixSourceShiftOdd u c γ).coeff i.val|≤(sixShiftBound (2*i.val+1) 3249:ℝ):=by
    intro i hi
    have hhq:|sixSourceQ u c γ|≤((3249:ℚ):ℝ)*(1:ℝ)^2:=by simpa using hqabs
    have hhΩ:|sixSourceOmega u c γ|≤(19/3:ℝ)*1:=by simpa using hΩ
    have h:=sixSourceOdd_scaled_bound u c γ 1 3249 i (by norm_num) hc' hhq hhΩ h29 h31 hg
      (fun m hm hm11=>by simpa using hOdd m (hi.trans hm) hm11)
    simpa using h
  refine ⟨?_,?_,?_⟩
  · intro i hi
    fin_cases i
    · change |sixSourceShiftSlots u c γ 27|≤((19/3:ℚ):ℝ)
      rw [hA27]
      simpa using hΩ
    · change |(sixSourceShiftEven u c).coeff 14|≤(sixShiftBound 28 3249:ℝ)
      exact hEvenShift (14:Fin 15) (by decide)
    · change |(sixSourceShiftEven u c).coeff 13|≤(sixShiftBound 26 3249:ℝ)
      exact hEvenShift (13:Fin 15) (by decide)
    · exact False.elim (hi rfl)
    · change |(sixSourceShiftEven u c).coeff 12|≤(sixShiftBound 24 3249:ℝ)
      exact hEvenShift (12:Fin 15) (by decide)
    · change |(sixSourceShiftOdd u c γ).coeff 11|≤(sixShiftBound 23 3249:ℝ)
      exact hOddShift (11:Fin 12) (by decide)
    · change |(sixSourceShiftEven u c).coeff 11|≤(sixShiftBound 22 3249:ℝ)
      exact hEvenShift (11:Fin 15) (by decide)
    · change |(sixSourceShiftOdd u c γ).coeff 10|≤(sixShiftBound 21 3249:ℝ)
      exact hOddShift (10:Fin 12) (by decide)
    · change |(sixSourceShiftEven u c).coeff 10|≤(sixShiftBound 20 3249:ℝ)
      exact hEvenShift (10:Fin 15) (by decide)
    · change |(sixSourceShiftOdd u c γ).coeff 9|≤(sixShiftBound 19 3249:ℝ)
      exact hOddShift (9:Fin 12) (by decide)
    · change |(sixSourceShiftEven u c).coeff 9|≤(sixShiftBound 18 3249:ℝ)
      exact hEvenShift (9:Fin 15) (by decide)
    · change |(sixSourceShiftOdd u c γ).coeff 8|≤(sixShiftBound 17 3249:ℝ)
      exact hOddShift (8:Fin 12) (by decide)
    · change |(sixSourceShiftEven u c).coeff 8|≤(sixShiftBound 16 3249:ℝ)
      exact hEvenShift (8:Fin 15) (by decide)
    · change |(sixSourceShiftOdd u c γ).coeff 7|≤(sixShiftBound 15 3249:ℝ)
      exact hOddShift (7:Fin 12) (by decide)
    · change |(sixSourceShiftEven u c).coeff 7|≤(sixShiftBound 14 3249:ℝ)
      exact hEvenShift (7:Fin 15) (by decide)
    · change |(sixSourceShiftOdd u c γ).coeff 6|≤(sixShiftBound 13 3249:ℝ)
      exact hOddShift (6:Fin 12) (by decide)
    · change |(sixSourceShiftEven u c).coeff 6|≤(sixShiftBound 12 3249:ℝ)
      exact hEvenShift (6:Fin 15) (by decide)
    · change |(sixSourceShiftOdd u c γ).coeff 5|≤(sixShiftBound 11 3249:ℝ)
      exact hOddShift (5:Fin 12) (by decide)
    · change |(sixSourceShiftEven u c).coeff 5|≤(sixShiftBound 10 3249:ℝ)
      exact hEvenShift (5:Fin 15) (by decide)
    · change |(sixSourceShiftOdd u c γ).coeff 4|≤(sixShiftBound 9 3249:ℝ)
      exact hOddShift (4:Fin 12) (by decide)
    · change |(sixSourceShiftEven u c).coeff 4|≤(sixShiftBound 8 3249:ℝ)
      exact hEvenShift (4:Fin 15) (by decide)
    · change |(sixSourceShiftOdd u c γ).coeff 3|≤(sixShiftBound 7 3249:ℝ)
      exact hOddShift (3:Fin 12) (by decide)
    · change |(sixSourceShiftEven u c).coeff 3|≤(sixShiftBound 6 3249:ℝ)
      exact hEvenShift (3:Fin 15) (by decide)
    · change |(sixSourceShiftOdd u c γ).coeff 2|≤(sixShiftBound 5 3249:ℝ)
      exact hOddShift (2:Fin 12) (by decide)
    · change |(sixSourceShiftOdd u c γ).coeff 1|≤(sixShiftBound 3 3249:ℝ)
      exact hOddShift (1:Fin 12) (by decide)
    · change |-c|≤((17/20:ℚ):ℝ)
      simpa using hc
  · change -3249≤sixSourceShiftSlots u c γ 25
    rw [hA25]
    exact hq.1
  · change sixSourceShiftSlots u c γ 25≤-1625
    rw [hA25]
    exact hq.2

/-- Original centered polynomial first central rectangle consumer,
given only actual raw bounds, original q/Omega guard and actual residual
row certificate. External interval calibration is derived above. -/
theorem sixTau00_centered_from_raw (x:Fin 31→ℝ)
    (hgamma:(sixCenteredInput x 29)^2=1)
    (hc:|sixCenteredInput x 30/16|≤17/20)
    (hΩ:|sixSourceOmega (sixCenteredInput x) (sixCenteredInput x 30/16)
        (sixCenteredInput x 29)|≤19/3)
    (hq:-3249≤sixSourceQ (sixCenteredInput x) (sixCenteredInput x 30/16)
        (sixCenteredInput x 29) ∧
      sixSourceQ (sixCenteredInput x) (sixCenteredInput x 30/16) (sixCenteredInput x 29)≤-1625)
    (hEven:∀ m:ℕ,3≤m→m≤14→
      |sixCenteredInput x (2*m)|≤(68/5:ℝ)^(16-m))
    (hOdd:∀ m:ℕ,1≤m→m≤11→
      |sixCenteredInput x (2*m+1)/sixCenteredInput x 29|≤50*(68/5:ℝ)^(14-m))
    (hrows:∀ v:Fin 38→ℝ,(∀ j,|v j|≤1)→∀ i:Fin 12,
      |(List.range 12 |>.map (sixTau00RowTerm (evalGraphReal sixTauOps
        (sixTau00InputReal v)) i.val)).sum-sixTau00RadReal i*v (Fin.natAdd 26 i)|<sixTau00RadReal i):
    Computes (inputs ℝ) 6 (centeredPoly 32 x):=by
  have hg:sixCenteredInput x 29≠0:=by
    intro h
    rw [h] at hgamma
    norm_num at hgamma
  have h32:sixCenteredInput x 32=1:=by norm_num [sixCenteredInput]
  have h31:sixCenteredInput x 31=0:=by norm_num [sixCenteredInput]
  have h30:sixCenteredInput x 30=16*(sixCenteredInput x 30/16):=by ring
  have hTarget:=sixTau00_target_from_source (sixCenteredInput x) (sixCenteredInput x 30/16)
    (sixCenteredInput x 29) hg h32 h31 h30 rfl hc hΩ hq hEven hOdd
  exact sixTau00_centered_computes x hgamma hTarget hrows

#print axioms sixTau00_target_from_source
#print axioms sixTau00_centered_from_raw
end
end ChapterSixVolume
