import SixSourceNormalize
import SixSourceCentralTarget
import SixOriginalBoxDomains
open Polynomial MultiplicationBudget Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000

/-- The exact original scale maximum, on the weight-two rowwise radius.
No choice of chart parameter is made independently of the source. -/
def sixSourceMax (x:Fin 31→ℝ):ℝ:=
  let u:=sixCenteredInput x
  let γ:=u 29
  let Z:=sixRadius (50*|γ|) (sixOriginalReorder x).1.1.2
  max (max (Z/(68/5)) (|γ|^(2/3:ℝ)))
    (max (Real.sqrt |sixSourceQ u (u 30/16) γ|/57)
      (|sixSourceOmega u (u 30/16) γ|/(19/3)))

/-- A gamma-dominant original target dilates to exactly one of the six
central signed intervals; all other raw source bounds are discharged. -/
theorem sixSource_gamma_dominant (x:Fin 31→ℝ)
    (hg:sixCenteredInput x 29≠0)
    (hdom:sixSourceMax x=|sixCenteredInput x 29|^(2/3:ℝ)):
    ∃ L:ℝ,0<L ∧ L^3=|sixCenteredInput x 29| ∧
      L^2=|sixCenteredInput x 29|^(2/3:ℝ) ∧
      let v:=sixCenteredInput (sixNormalize x L)
      (v 29)^2=1 ∧ |v 30/16|≤17/20 ∧
      |sixSourceOmega v (v 30/16) (v 29)|≤19/3 ∧
      (∃ i:Fin 6,sixCentralContains i (sixSourceQ v (v 30/16) (v 29))) ∧
      (∀ m:ℕ,3≤m→m≤14→|v (2*m)|≤(68/5:ℝ)^(16-m)) ∧
      (∀ m:ℕ,1≤m→m≤11→|v (2*m+1)/v 29|≤50*(68/5:ℝ)^(14-m)):=by
  obtain ⟨L,hL,hL3,hL2⟩:=sixNormalize_exists _ hg
  let u:=sixCenteredInput x
  let v:=sixCenteredInput (sixNormalize x L)
  let γ:=u 29
  let Z:=sixRadius (50*|γ|) (sixOriginalReorder x).1.1.2
  let q:=sixSourceQ u (u 30/16) γ
  let Ω:=sixSourceOmega u (u 30/16) γ
  let z:=max (max (Z/(68/5)) (|γ|^(2/3:ℝ))) (max (Real.sqrt |q|/57) (|Ω|/(19/3)))
  have hz:z=L^2:=hdom.trans hL2.symm
  have hZ : Z/(68/5)≤z:=(le_max_left _ _).trans (le_max_left _ _)
  have hΩ : |Ω|/(19/3)≤z:=(le_max_right _ _).trans (le_max_right _ _)
  have hq : Real.sqrt |q|/57≤z:=(le_max_left _ _).trans (le_max_right _ _)
  rw [hz] at hZ hΩ hq
  have hR : Z≤(68/5:ℝ)*L^2:=by
    have h:Z≤L^2*(68/5:ℝ):=(div_le_iff₀ (by norm_num:(0:ℝ)<68/5)).mp hZ
    simpa [mul_comm] using h
  have hd:|Ω|≤(19/3:ℝ)*L^2:=by
    have h:|Ω|≤L^2*(19/3:ℝ):=(div_le_iff₀ (by norm_num:(0:ℝ)<19/3)).mp hΩ
    simpa [mul_comm] using h
  have hq1:Real.sqrt |q|≤57*L^2:=by
    have h:Real.sqrt |q|≤L^2*(57:ℝ):=(div_le_iff₀ (by norm_num:(0:ℝ)<57)).mp hq
    simpa [mul_comm] using h
  have hq2:|q|≤3249*L^4:=by
    have h:=pow_le_pow_left₀ (Real.sqrt_nonneg |q|) hq1 2
    rw [Real.sq_sqrt (abs_nonneg q)] at h
    exact h.trans_eq (by ring)
  obtain ⟨_,_,hΩ',hq'⟩:=sixNormalize_top x L hL hg
  have hΩn:|sixSourceOmega v (v 30/16) (v 29)|≤19/3:=by
    change |sixSourceOmega (sixCenteredInput (sixNormalize x L))
      (sixCenteredInput (sixNormalize x L) 30/16) (sixCenteredInput (sixNormalize x L) 29)|≤19/3
    rw [hΩ',abs_div,abs_of_pos (pow_pos hL _)]
    exact (div_le_iff₀ (pow_pos hL _)).mpr hd
  have hqn:|sixSourceQ v (v 30/16) (v 29)|≤3249:=by
    change |sixSourceQ (sixCenteredInput (sixNormalize x L))
      (sixCenteredInput (sixNormalize x L) 30/16) (sixCenteredInput (sixNormalize x L) 29)|≤3249
    rw [hq',abs_div,abs_of_pos (pow_pos hL _)]
    exact (div_le_iff₀ (pow_pos hL _)).mpr hq2
  obtain ⟨hc,he,ho⟩:=sixNormalize_raw_of_radius x L hL hL3 hR
  obtain ⟨hql,hqh⟩:=abs_le.mp hqn
  exact ⟨L,hL,hL3,hL2,sixNormalize_gamma_sq x L hL hL3,hc,hΩn,
    sixCentralIntervals_cover _ hql hqh,he,ho⟩

/-- The actual source for the first central signed interval, with all
original raw conditions derived from the gamma-dominant scale. The
remaining hrows argument is exactly that original numerical box. -/
theorem sixSource_gamma_first_chart (x:Fin 31→ℝ)
    (hg:sixCenteredInput x 29≠0)
    (hdom:sixSourceMax x=|sixCenteredInput x 29|^(2/3:ℝ))
    (hq0:let u:=sixCenteredInput x;
      -3249 * (|u 29|^(2/3:ℝ))^2≤sixSourceQ u (u 30/16) (u 29) ∧
      sixSourceQ u (u 30/16) (u 29)≤ -1625*(|u 29|^(2/3:ℝ))^2)
    (hrows:∀ v:Fin 38→ℝ,(∀ j,|v j|≤1)→∀ i:Fin 12,
      |(List.range 12 |>.map (sixTau00RowTerm (evalGraphReal sixTauOps
        (sixTau00InputReal v)) i.val)).sum-sixTau00RadReal i*v (Fin.natAdd 26 i)|<sixTau00RadReal i):
    Computes (inputs ℝ) 6 (centeredPoly 32 x):=by
  obtain ⟨L,hL,_,hL2,hγ,hc,hΩn,_,he,ho⟩:=sixSource_gamma_dominant x hg hdom
  let v:=sixCenteredInput (sixNormalize x L)
  obtain ⟨_,_,_,hq'⟩:=sixNormalize_top x L hL hg
  have hqn:-3249≤sixSourceQ v (v 30/16) (v 29) ∧
      sixSourceQ v (v 30/16) (v 29)≤ -1625:=by
    change -3249≤sixSourceQ (sixCenteredInput (sixNormalize x L))
      (sixCenteredInput (sixNormalize x L) 30/16) (sixCenteredInput (sixNormalize x L) 29) ∧
      sixSourceQ (sixCenteredInput (sixNormalize x L))
      (sixCenteredInput (sixNormalize x L) 30/16) (sixCenteredInput (sixNormalize x L) 29)≤ -1625
    rw [hq']
    dsimp only at hq0
    rw [←hL2,←pow_mul] at hq0
    exact ⟨(le_div_iff₀ (pow_pos hL _)).mpr hq0.1,
      (div_le_iff₀ (pow_pos hL _)).mpr hq0.2⟩
  exact sixNormalize_restore x L hL
    (sixTau00_centered_from_raw (sixNormalize x L)
      hγ hc hΩn hqn he ho hrows)

#print axioms sixSource_gamma_dominant
#print axioms sixSource_gamma_first_chart
end
end ChapterSixVolume
