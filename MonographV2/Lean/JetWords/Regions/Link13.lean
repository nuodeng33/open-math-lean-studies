import JetWords.Regions.Link12
import SevenCubeTopological
import JetWords.Regions.Link09
import JetWords.Regions.Link11
import SevenTKBadCover

-- SevenCentralCheckedBoxBundle.lean
section
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

/-- Precisely the ten original fields with fixed given d, expressed as a
propositional conjunction rather than a dependent record. -/
def SevenCentralBoxGood (i:Fin 10) (d:SevenConeBoxData):Prop:=
  SevenCentralPExact i d ∧ SevenCentralEExact i d ∧
  (∀ j,0<d.r j) ∧ (∀ j,0<d.e j) ∧
  Function.Injective d.B0.mulVec ∧ SevenCentralRowsExact i d ∧
  0<sevenCentralGuardLower d ∧ sevenConePointWidth d 21<d.x0 21 ∧
  SevenCentralEndpointLow i d ∧ SevenCentralEndpointHigh i d

def SevenCentralCheckedBox (i:Fin 10):Prop:=
  ∃ d:SevenConeBoxData,SevenCentralBoxGood i d

namespace SevenCentralBoxGood
theorem p_exact {i:Fin 10} {d:SevenConeBoxData} (B:SevenCentralBoxGood i d):
    SevenCentralPExact i d:=B.1
theorem e_exact {i:Fin 10} {d:SevenConeBoxData} (B:SevenCentralBoxGood i d):
    SevenCentralEExact i d:=B.2.1
theorem r_pos {i:Fin 10} {d:SevenConeBoxData} (B:SevenCentralBoxGood i d):
    ∀ j,0<d.r j:=B.2.2.1
theorem e_pos {i:Fin 10} {d:SevenConeBoxData} (B:SevenCentralBoxGood i d):
    ∀ j,0<d.e j:=B.2.2.2.1
theorem invertible {i:Fin 10} {d:SevenConeBoxData} (B:SevenCentralBoxGood i d):
    Function.Injective d.B0.mulVec:=B.2.2.2.2.1
theorem rows {i:Fin 10} {d:SevenConeBoxData} (B:SevenCentralBoxGood i d):
    SevenCentralRowsExact i d:=B.2.2.2.2.2.1
theorem guard {i:Fin 10} {d:SevenConeBoxData} (B:SevenCentralBoxGood i d):
    0<sevenCentralGuardLower d:=B.2.2.2.2.2.2.1
theorem kap {i:Fin 10} {d:SevenConeBoxData} (B:SevenCentralBoxGood i d):
    sevenConePointWidth d 21<d.x0 21:=B.2.2.2.2.2.2.2.1
theorem endpoints {i:Fin 10} {d:SevenConeBoxData} (B:SevenCentralBoxGood i d):
    SevenCentralEndpointLow i d ∧ SevenCentralEndpointHigh i d:=
  B.2.2.2.2.2.2.2.2
end SevenCentralBoxGood
end
end ChapterSixVolume
end

-- SevenCentralCheckedBoxData.lean
section
open Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
theorem sevenCentralActualPoint_left_bounds (d:SevenConeBoxData) (r c Ω s0 s1:ℝ)
    (b:Fin 45→ℝ) (w:SevenCentralJoin) (hw:w∈RealBox (sevenCentralLo d.r s0) (sevenCentralHi d.r s1)):
    ∀ j:Fin 36,-d.r j≤leftPart (m:=36) (n:=38) (sevenCentralActualPoint r c Ω b w) j ∧
      leftPart (m:=36) (n:=38) (sevenCentralActualPoint r c Ω b w) j≤d.r j:=by
  intro j
  simp only [sevenCentralActualPoint,leftPart,pack,Fin.addCases_left]
  constructor
  · simpa only [sevenCentralLo,pack,Fin.addCases_left] using hw.1 (Fin.castAdd 1 j)
  · simpa only [sevenCentralHi,pack,Fin.addCases_left] using hw.2 (Fin.castAdd 1 j)

end
end ChapterSixVolume
end

-- SevenCentralCheckedBoxFull.lean
section
open Set Polynomial MultiplicationBudget
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def SevenActualWindowBound (Q:SevenRect) (c Ω:ℝ) (b:Fin 45→ℝ):Prop:=
  ∀ s0 s1 s:ℝ,0≤s0→s∈Icc s0 s1→∀ j:Fin 38,
    |sevenCentralOmegaTarget (sevenWindowR Q) c Ω b s j-
      sevenWindowP Q s0 s1 (sevenWindowR Q) j|≤sevenWindowE Q s0 s1 (sevenWindowR Q) j

theorem sevenCentralCheckedRows (i:Fin 10) (d:SevenConeBoxData) (B:SevenCentralBoxGood i d):
    ∀ w∈RealBox (sevenConeBoxLo d) (sevenConeBoxHi d),∀ j:Fin 36,
      |leftPart (m:=36) (n:=38) w j-
      (d.B0.mulVec (sevenCentralRawRoot d (sevenWindowR (rects i)) w)) j|<d.r j:=by
  intro w hw j
  obtain ⟨v,hv,rfl⟩:=sevenConeBox_normalize_exists d B.r_pos B.e_pos w hw
  rw [abs_sub_comm]
  simp only [sevenConeNormalizedPoint,left_pack]
  exact B.rows v hv j

theorem sevenCentralCheckedFullWindow (i:Fin 10) (d:SevenConeBoxData) (B:SevenCentralBoxGood i d)
    (c Ω:ℝ) (b:Fin 45→ℝ) (hwindow:SevenActualWindowBound (rects i) c Ω b):
    ∀ s∈Icc (rects i).slo (rects i).shi,∀ j:Fin 38,
      d.p j-d.e j≤sevenCentralOmegaTarget (sevenWindowR (rects i)) c Ω b s j ∧
      sevenCentralOmegaTarget (sevenWindowR (rects i)) c Ω b s j≤d.p j+d.e j:=by
  intro s hmem j
  have hs:=rects_scale i
  have h:=abs_le.mp (hwindow (rects i).slo (rects i).shi s hs.1.le hmem j)
  rw [B.p_exact,B.e_exact]
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

theorem sevenCentralCheckedGuard (i:Fin 10) (d:SevenConeBoxData) (B:SevenCentralBoxGood i d):
    ∀ w∈RealBox (sevenConeBoxLo d) (sevenConeBoxHi d),
      evalGraphReal sevenCubeOps (sevenCentralRawInput d (sevenWindowR (rects i)) w)
        (sevenCubeEnds[36]!)≠0:=
  fun w hw=>(sevenCentralGuard_affine d (sevenWindowR (rects i))
    sevenCubeGraphTopological B.guard w hw).ne'

theorem sevenCentralCheckedKap (i:Fin 10) (d:SevenConeBoxData) (B:SevenCentralBoxGood i d):
    ∀ w∈RealBox (sevenConeBoxLo d) (sevenConeBoxHi d),
      0<sevenCentralRawInput d (sevenWindowR (rects i)) w 21:=by
  intro w hw
  have h:=abs_le.mp (sevenConePoint_width d w hw (21:Fin 37))
  change 0<sevenConePoint d w 21
  linarith [h.1,B.kap]

#print axioms sevenCentralCheckedRows
#print axioms sevenCentralCheckedFullWindow
#print axioms sevenCentralCheckedGuard
#print axioms sevenCentralCheckedKap
end
end ChapterSixVolume
end

-- SevenCentralCheckedBoxEndpoints.lean
section
open Set Polynomial MultiplicationBudget
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
-- The original dependent projection binder triggers a linter-only whnf timeout;
-- the three actual theorem proofs succeed under the normal kernel.
set_option linter.constructorNameAsVariable false

theorem sevenCentralCheckedEndpoint (i:Fin 10) (d:SevenConeBoxData)
    (c Ω:ℝ) (b:Fin 45→ℝ) (hwindow:SevenActualWindowBound (rects i) c Ω b)
    (s:ℝ) (hs0:0≤s) (w:SevenCentralJoin)
    (hw:w∈RealBox (sevenCentralLo d.r (rects i).slo) (sevenCentralHi d.r (rects i).shi))
    (hsw:sevenCentralScaleCoord w=s):
    let W:=sevenCentralActualPoint (sevenWindowR (rects i)) c Ω b w
    let p:=sevenWindowP (rects i) s s (sevenWindowR (rects i))
    let e:=sevenWindowE (rects i) s s (sevenWindowR (rects i))
    (sevenConePointWidth (sevenCentralEndpointBox d p e) 5<
      (sevenCentralEndpointBox d p e).x0 5-s^3→
      s^3<sevenCentralRawInput d (sevenWindowR (rects i)) W 5) ∧
    (sevenConePointWidth (sevenCentralEndpointBox d p e) 5<
      s^3-(sevenCentralEndpointBox d p e).x0 5→
      sevenCentralRawInput d (sevenWindowR (rects i)) W 5<s^3):=by
  intro W p e
  have hz:=sevenCentralActualPoint_left_bounds d (sevenWindowR (rects i)) c Ω
    (rects i).slo (rects i).shi b w hw
  have ht:∀ j:Fin 38,p j-e j≤rightPart (m:=36) (n:=38) W j ∧
      rightPart (m:=36) (n:=38) W j≤p j+e j:=by
    intro j
    have h:=abs_le.mp (hwindow s s s hs0 ⟨le_rfl,le_rfl⟩ j)
    have he:rightPart (m:=36) (n:=38) W j=
        sevenCentralOmegaTarget (sevenWindowR (rects i)) c Ω b s j:=by
      simp only [W,sevenCentralActualPoint,right_pack,hsw]
    rw [he]
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  exact sevenCentralEndpointMargin d p e W s hz ht

theorem sevenCentralCheckedLow (i:Fin 10) (d:SevenConeBoxData) (B:SevenCentralBoxGood i d)
    (c Ω:ℝ) (b:Fin 45→ℝ) (hwindow:SevenActualWindowBound (rects i) c Ω b):
    ∀ w∈RealBox (sevenCentralLo d.r (rects i).slo) (sevenCentralHi d.r (rects i).shi),
      sevenCentralScaleCoord w=(rects i).slo→
      (rects i).slo^3<sevenCentralRawInput d (sevenWindowR (rects i))
        (sevenCentralActualPoint (sevenWindowR (rects i)) c Ω b w) 5:=by
  intro w hw he
  obtain ⟨hlo,_hhi⟩:=B.endpoints
  exact (sevenCentralCheckedEndpoint i d c Ω b hwindow (rects i).slo
    (rects_scale i).1.le w hw he).1 hlo

theorem sevenCentralCheckedHigh (i:Fin 10) (d:SevenConeBoxData) (B:SevenCentralBoxGood i d)
    (c Ω:ℝ) (b:Fin 45→ℝ) (hwindow:SevenActualWindowBound (rects i) c Ω b):
    ∀ w∈RealBox (sevenCentralLo d.r (rects i).slo) (sevenCentralHi d.r (rects i).shi),
      sevenCentralScaleCoord w=(rects i).shi→
      sevenCentralRawInput d (sevenWindowR (rects i))
        (sevenCentralActualPoint (sevenWindowR (rects i)) c Ω b w) 5<(rects i).shi^3:=by
  intro w hw he
  have hs:=rects_scale i
  obtain ⟨_hlo,hhi⟩:=B.endpoints
  exact (sevenCentralCheckedEndpoint i d c Ω b hwindow (rects i).shi
    (hs.1.trans hs.2).le w hw he).2 hhi

#print axioms sevenCentralCheckedEndpoint
#print axioms sevenCentralCheckedLow
#print axioms sevenCentralCheckedHigh
end
end ChapterSixVolume
end

-- SevenCentralCheckedRectangles.lean
section
open Set Polynomial MultiplicationBudget
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

theorem sevenCentralComputes_one_checked_rectangle (i:Fin 10) (d:SevenConeBoxData) (B:SevenCentralBoxGood i d)
    (c γ Ω:ℝ) (b:Fin 45→ℝ) (hwindow:SevenActualWindowBound (rects i) c Ω b)
    (hγ:γ^2=1) (htop:b 44=1 ∧ b 43=0 ∧ b 42=0 ∧ b 41=1 ∧ b 39=Ω):
    Computes (inputs ℝ) 7 (decodeSlots ((X:P)^2+C c) (C γ*X) b):=by
  have hs:=rects_scale i
  exact sevenCentralComputes_from_checked_box d (sevenWindowR (rects i)) c γ Ω
    (rects i).slo (rects i).shi b sevenCubeGraphTopological hs.1 hs.2 hγ htop
    B.r_pos B.invertible (sevenCentralCheckedFullWindow i d B c Ω b hwindow)
    (sevenCentralCheckedRows i d B) (sevenCentralCheckedGuard i d B) (sevenCentralCheckedKap i d B)
    (sevenCentralCheckedLow i d B c Ω b hwindow) (sevenCentralCheckedHigh i d B c Ω b hwindow)

/-- Actual central consumer, preserving full ten original rectangles,
same r at both scale endpoints, no intermediate sign restriction, and all
four low free output coefficients. Concrete checked boxes are still needed. -/
theorem sevenCentralComputes_from_checked_rectangles
    (cert:∀ i:Fin 10,SevenCentralCheckedBox i)
    (R:ℝ) (y:ℕ→ℝ) (c γ Δ:ℝ)
    (h0:0≤R) (hR:R^3≤2) (h42:|y 42|≤R^2)
    (hy:∀ j∈slots,|y j|≤R^(44-j))
    (hc:c=y 42/22) (hγ:|γ|=1) (hΩ:|Δ/γ|≤23/100):
    Computes (inputs ℝ) 7 (sevenRawPhysicalPolynomial y c γ Δ):=by
  obtain ⟨i,_,hwindow⟩:=sevenCentralRadiusRectangle R y c γ Δ h0 hR h42 hy hc hγ hΩ
  have hγ0:γ≠0:=by intro e;simp [e] at hγ
  have hγ2:γ^2=1:=by rw [←sq_abs γ,hγ];norm_num
  obtain ⟨d,B⟩:=cert i
  have h:=sevenCentralComputes_one_checked_rectangle i d B c γ (Δ/γ)
    (sevenPhysicalSlots y c γ Δ) hwindow hγ2 (sevenPhysicalSlots_top y c γ Δ hγ0)
  rw [sevenPhysicalSlots_decode_raw y c γ Δ hγ0] at h
  exact h
#print axioms sevenCentralComputes_from_checked_rectangles
end
end ChapterSixVolume
end

-- SevenNormalizedSufficient.lean
section
open Polynomial MultiplicationBudget
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

abbrev SevenMode0AllRows:Prop:=
  ∀ v:SevenConeJoin,(∀ j,|v j|≤1)→∀ i:Fin 36,
    |(sevenMode0Data.B0.mulVec (sevenConeBoxRoot sevenMode0Data
        (sevenConeNormalizedPoint sevenMode0Data v))) i-
      sevenMode0Data.r i*leftPart (m:=36) (n:=38) v i|<sevenMode0Data.r i

theorem sevenRawPhysicalMonomial_eq (y:ℕ→ℝ) (hTop:y 44=1 ∧ y 43=0):
    sevenRawPhysicalPolynomial y (y 42/22) (y 41) (y 39-20*(y 42/22)*y 41)=sevenRawMonomial y:=by
  rw [sevenRawPhysicalPolynomial_coeffList]
  congr 1
  funext j
  unfold sevenRawCoeffList
  by_cases h44:j=44
  · subst j;norm_num [hTop.1]
  · rw [ite_eq_right h44]
    by_cases h43:j=43
    · subst j;simp [hTop.2]
    · rw [ite_eq_right h43]
      by_cases h42:j=42
      · subst j;norm_num;ring
      · rw [ite_eq_right h42]
        by_cases h41:j=41
        · subst j;rfl
        · rw [ite_eq_right h41]
          by_cases h39:j=39
          · subst j;norm_num;ring
          · rw [ite_eq_right h39]

/-- First original sufficient test after normalizing |gamma|=1.
This covers every Omega: small by the ten original rectangles, large
by the genuine original translated-cone box0. -/
theorem sevenNormalizedCentral_sufficient (hrows:SevenMode0AllRows)
    (cert:∀ i:Fin 10,SevenCentralCheckedBox i)
    (R:ℝ) (y:ℕ→ℝ) (c γ Δ:ℝ)
    (h0:0≤R) (hR:R^3≤2) (h42:|y 42|≤R^2)
    (hy:∀ j∈slots,|y j|≤R^(44-j))
    (hc:c=y 42/22) (hγ:|γ|=1):
    Computes (inputs ℝ) 7 (sevenRawPhysicalPolynomial y c γ Δ):=by
  by_cases hΩ:|Δ/γ|≤23/100
  · exact sevenCentralComputes_from_checked_rectangles cert R y c γ Δ h0 hR h42 hy hc hγ hΩ
  · have hΩ':(23/100:ℝ)≤|Δ/γ|:=le_of_lt (lt_of_not_ge hΩ)
    have hγ0:γ≠0:=by intro e;simp [e] at hγ
    have hΩ0:Δ/γ≠0:=by
      intro e;rw [e,abs_zero] at hΩ';norm_num at hΩ'
    have hγ2:γ^2=1:=by rw [←sq_abs γ,hγ];norm_num
    have hcD:|c|≤(159/100:ℝ)/22:=by
      rw [hc,abs_div,abs_of_nonneg (by norm_num : 0≤(22:ℝ))]
      exact div_le_div_of_nonneg_right (h42.trans (sevenCentralRadiusSq h0 hR)) (by norm_num)
    have hv (j:Fin 36):
        |sevenPhysicalSlot y c γ Δ (sevenGraphActiveIndex j)|≤
          ((1123/100:ℝ)*|Δ/γ|)^coneWeight (sevenGraphActiveIndex j):=by
      apply le_trans (sevenPhysicalSlot_shiftBR y c γ Δ (159/100) 2 |Δ/γ|
        hγ0 (by norm_num) (by norm_num) hcD le_rfl
        (fun l hlo hhi=>sevenCentralRawEven_from_radius R y h0 hR hy l hlo hhi) ?_ j)
        (sevenShiftBR_centralThreshold j _ hΩ').le
      intro l hlo hhi
      rw [abs_div,hγ,div_one]
      exact sevenCentralRawOdd_from_radius R y h0 hR hy l hlo hhi
    have hC:(1123/100:ℝ)*(23/100)≤(1123/100:ℝ)*|Δ/γ|:=
      mul_le_mul_of_nonneg_left hΩ' (by norm_num)
    have hC0:0≤(1123/100:ℝ)*(23/100):=by norm_num
    have h7:γ^2≤((1123/100:ℝ)*|Δ/γ|)^3:=by
      rw [hγ2]
      have h: (1:ℝ) < ((1123/100:ℝ)*(23/100))^3:=by norm_num
      exact h.le.trans (pow_le_pow_left₀ hC0 hC _)
    have h8:|c*γ^2|≤((1123/100:ℝ)*|Δ/γ|)^4:=by
      rw [hγ2,mul_one]
      have h:(159/100:ℝ)/22<((1123/100:ℝ)*(23/100))^4:=by norm_num
      exact hcD.trans (h.le.trans (pow_le_pow_left₀ hC0 hC _))
    have h:=sevenMode0Computes_from_normalized_rows c γ (Δ/γ) (sevenPhysicalSlots y c γ Δ) hΩ0
      (sevenPhysicalSlots_top y c γ Δ hγ0) hv h7 h8 hrows
    rw [sevenPhysicalSlots_decode_raw y c γ Δ hγ0] at h
    exact h

/-- Second original sufficient test after the R=1 normalization.
The exact t=√|γ| and the literal Δ bound are retained. -/
theorem sevenNormalizedOuter_sufficient (hrows:SevenMode0AllRows)
    (y:ℕ→ℝ) (c γ Δ:ℝ)
    (hγ:γ≠0) (hsmall:2*|γ|<1) (hΔ:(1/10:ℝ)*Real.sqrt |γ|≤|Δ|)
    (h42:|c|≤1/22) (hy:∀ j∈slots,|y j|≤1):
    Computes (inputs ℝ) 7 (sevenRawPhysicalPolynomial y c γ Δ):=by
  let t:=Real.sqrt |γ|
  have ht:0<t:=Real.sqrt_pos.2 (abs_pos.mpr hγ)
  have ht2:t^2=|γ|:=Real.sq_sqrt (abs_nonneg _)
  have hT:t≤708/1000:=by
    by_contra! hn
    have hp:=pow_le_pow_left₀ (by norm_num : 0≤(708/1000:ℝ)) hn.le 2
    rw [ht2] at hp
    nlinarith
  have hΩ:(1/10:ℝ)/t≤|Δ/γ|:=by
    rw [abs_div,←ht2]
    apply (le_div_iff₀ (pow_pos ht 2)).2
    have he:(1/10:ℝ)/t*t^2=(1/10:ℝ)*t:=by field_simp
    rw [he]
    exact hΔ
  have hΩ0:Δ/γ≠0:=by
    intro e;rw [e,abs_zero] at hΩ
    exact (not_le_of_gt (div_pos (by norm_num) ht)) hΩ
  have hE:∀ l,3≤l→l≤20→|y (2*l)|≤(1:ℝ)^(22-l):=by
    intro l hlo hhi
    have hm:2*l∈slots:=by simp [slots];omega
    simpa using hy (2*l) hm
  have hO:∀ l,1≤l→l≤18→|y (2*l+1)/γ|≤(t^2)⁻¹*(1:ℝ)^(20-l):=by
    intro l hlo hhi
    have hm:2*l+1∈slots:=by simp [slots];omega
    rw [abs_div,←ht2,one_pow,mul_one,←one_div]
    exact div_le_div_of_nonneg_right (hy (2*l+1) hm) (pow_nonneg ht.le _)
  have hv (j:Fin 36):|sevenPhysicalSlot y c γ Δ (sevenGraphActiveIndex j)|≤
      ((1123/100:ℝ)*|Δ/γ|)^coneWeight (sevenGraphActiveIndex j):=
    (sevenPhysicalSlot_shiftBR y c γ Δ 1 (t^2)⁻¹ |Δ/γ| hγ (by norm_num) (by positivity)
      h42 le_rfl hE hO j).trans (sevenShiftBR_outerThreshold j t |Δ/γ| ht hT hΩ).le
  have hγ2:γ^2=t^4:=by rw [←sq_abs γ,←ht2,←pow_mul]
  have hC:(1123/100:ℝ)*((1/10)/t)≤(1123/100:ℝ)*|Δ/γ|:=
    mul_le_mul_of_nonneg_left hΩ (by norm_num)
  have hC0:0≤(1123/100:ℝ)*((1/10)/t):=by positivity
  have h7:γ^2≤((1123/100:ℝ)*|Δ/γ|)^3:=by
    rw [hγ2]
    refine le_trans ?_ (pow_le_pow_left₀ hC0 hC _)
    have hnum:(708/1000:ℝ)^7<((1123/100:ℝ)*(1/10))^3:=by norm_num
    have hp: t^7≤((1123/100:ℝ)*(1/10))^3:=
      (pow_le_pow_left₀ ht.le hT 7).trans hnum.le
    apply (mul_le_mul_iff_right₀ (pow_pos ht 3)).mp
    rw [←pow_add,show 3+4=7 by decide,←mul_pow]
    have he:t*((1123/100:ℝ)*((1/10)/t))=(1123/100:ℝ)*(1/10):=by field_simp
    rw [he]
    exact hp
  have h8:|c*γ^2|≤((1123/100:ℝ)*|Δ/γ|)^4:=by
    rw [hγ2,abs_mul,abs_of_nonneg (pow_nonneg ht.le _)]
    refine (mul_le_mul_of_nonneg_right h42 (pow_nonneg ht.le _)).trans ?_
    refine le_trans ?_ (pow_le_pow_left₀ hC0 hC _)
    have hnum:(708/1000:ℝ)^8/22<((1123/100:ℝ)*(1/10))^4:=by norm_num
    have hp:t^8/22≤((1123/100:ℝ)*(1/10))^4:=
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ ht.le hT 8) (by norm_num)).trans hnum.le
    apply (mul_le_mul_iff_right₀ (pow_pos ht 4)).mp
    rw [←mul_pow]
    have he:t*((1123/100:ℝ)*((1/10)/t))=(1123/100:ℝ)*(1/10):=by field_simp
    rw [he]
    calc
      _=t^8/22:=by ring
      _≤_:=hp
  have h:=sevenMode0Computes_from_normalized_rows c γ (Δ/γ) (sevenPhysicalSlots y c γ Δ) hΩ0
    (sevenPhysicalSlots_top y c γ Δ hγ) hv h7 h8 hrows
  rw [sevenPhysicalSlots_decode_raw y c γ Δ hγ] at h
  exact h

#print axioms sevenNormalizedCentral_sufficient
#print axioms sevenNormalizedOuter_sufficient
end
end ChapterSixVolume
end

-- SevenOriginalSufficiency.lean
section
open Polynomial MultiplicationBudget
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

def sevenOriginalNormalize (L:ℝ) (y:ℕ→ℝ) (j:ℕ):ℝ:=y j/L^(44-j)

theorem sevenOriginalNormalize_bound (L R:ℝ) (y:ℕ→ℝ) (hL:0<L) (j:ℕ)
    (hy:|y j|≤R^(44-j)):
    |sevenOriginalNormalize L y j|≤(R/L)^(44-j):=by
  unfold sevenOriginalNormalize
  rw [abs_div,abs_of_nonneg (pow_nonneg hL.le _),div_pow]
  exact div_le_div_of_nonneg_right hy (pow_nonneg hL.le _)

theorem sevenOriginalNormalize_top (L:ℝ) (y:ℕ→ℝ) (hTop:y 44=1 ∧ y 43=0):
    sevenOriginalNormalize L y 44=1 ∧ sevenOriginalNormalize L y 43=0:=by
  norm_num [sevenOriginalNormalize,hTop.1,hTop.2]

/-- Original high parameters are homogeneous of exactly degrees 3 and 5
under the weighted polynomial dilation. -/
theorem sevenOriginalNormalize_delta (L:ℝ) (y:ℕ→ℝ) (hL:L≠0):
    sevenOriginalNormalize L y 39-
      20*(sevenOriginalNormalize L y 42/22)*sevenOriginalNormalize L y 41=
      (y 39-20*(y 42/22)*y 41)/L^5:=by
  norm_num [sevenOriginalNormalize]
  field_simp

/-- Original ADJOINT-CONE-44 both sufficient regions for the same complete
centered monic polynomial. R is the original weighted radius, expressed
via its true per-coefficient inequalities, not a substituted sample. -/
theorem sevenOriginalSufficiency (hrows:SevenMode0AllRows)
    (cert:∀ i:Fin 10,SevenCentralCheckedBox i)
    (R:ℝ) (y:ℕ→ℝ) (hR:0≤R) (hTop:y 44=1 ∧ y 43=0)
    (hγ:y 41≠0) (h42:|y 42|≤R^2) (hy:∀ j∈slots,|y j|≤R^(44-j))
    (hTest:R^3≤2*|y 41| ∨
      (1/10:ℝ)*Real.sqrt (|y 41| *R^7)≤|y 39-20*(y 42/22)*y 41|):
    Computes (inputs ℝ) 7 (sevenRawMonomial y):=by
  by_cases hLarge:R^3≤2*|y 41|
  · let L:ℝ:=|y 41|^(1/3:ℝ)
    let z:=sevenOriginalNormalize L y
    have hL:0<L:=Real.rpow_pos_of_pos (abs_pos.mpr hγ) _
    have hL3:L^3=|y 41|:=by
      dsimp [L]
      rw [←Real.rpow_mul_natCast (abs_nonneg (y 41)) (1/3:ℝ) 3]
      norm_num
    have hγz:|z 41|=1:=by
      norm_num [z,sevenOriginalNormalize]
      rw [abs_div,abs_of_nonneg (pow_nonneg hL.le 3),hL3,div_self (abs_pos.mpr hγ).ne']
    have hRz:(R/L)^3≤2:=by
      rw [div_pow]
      apply (div_le_iff₀ (pow_pos hL 3)).2
      simpa only [hL3] using hLarge
    have h42z:|z 42|≤(R/L)^2:=sevenOriginalNormalize_bound L R y hL 42 h42
    have hyz:∀ j∈slots,|z j|≤(R/L)^(44-j):=
      fun j hj=>sevenOriginalNormalize_bound L R y hL j (hy j hj)
    have h:=sevenNormalizedCentral_sufficient hrows cert (R/L) z (z 42/22) (z 41)
      (z 39-20*(z 42/22)*z 41) (div_nonneg hR hL.le) hRz h42z hyz rfl hγz
    rw [sevenRawPhysicalMonomial_eq z (sevenOriginalNormalize_top L y hTop)] at h
    exact sevenRawMonomial_computes_dilate L hL.ne' y h
  · have hSmall:2*|y 41|<R^3:=lt_of_not_ge hLarge
    have hR0:0<R:=by
      by_contra! hn
      have he:R=0:=le_antisymm hn hR
      rw [he] at hSmall
      nlinarith [abs_pos.mpr hγ]
    have hΔ:=hTest.resolve_left hLarge
    let z:=sevenOriginalNormalize R y
    have hγz:z 41≠0:=by
      norm_num [z,sevenOriginalNormalize]
      exact ⟨hγ,hR0.ne'⟩
    have hsmallz:2*|z 41|<1:=by
      norm_num [z,sevenOriginalNormalize]
      rw [abs_div,abs_of_nonneg (pow_nonneg hR _),←mul_div_assoc]
      exact (div_lt_iff₀ (pow_pos hR0 3)).2 (by simpa using hSmall)
    have hslot:∀ j∈slots,|z j|≤1:=by
      intro j hj
      have hh:=sevenOriginalNormalize_bound R R y hR0 j (hy j hj)
      simpa only [z,div_self hR0.ne',one_pow] using hh
    have h42z:|z 42/22|≤1/22:=by
      have hh:=sevenOriginalNormalize_bound R R y hR0 42 h42
      have hz:|z 42|≤1:=by simpa only [z,div_self hR0.ne',one_pow] using hh
      rw [abs_div,abs_of_nonneg (by norm_num : 0≤(22:ℝ))]
      exact div_le_div_of_nonneg_right hz (by norm_num)
    have hroot:Real.sqrt (|y 41| *R^7)=R^5*Real.sqrt |z 41|:=by
      have hsq:(R^5*Real.sqrt |z 41|)^2=|y 41| *R^7:=by
        rw [mul_pow,Real.sq_sqrt (abs_nonneg _)]
        norm_num [z,sevenOriginalNormalize]
        rw [abs_div,abs_of_nonneg (pow_nonneg hR _)]
        field_simp
      rw [←hsq,Real.sqrt_sq_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg hR _) (Real.sqrt_nonneg _))]
    have hΔz:(1/10:ℝ)*Real.sqrt |z 41|≤|z 39-20*(z 42/22)*z 41|:=by
      change _≤|sevenOriginalNormalize R y 39-
          20*(sevenOriginalNormalize R y 42/22)*sevenOriginalNormalize R y 41|
      rw [sevenOriginalNormalize_delta R y hR0.ne',abs_div,abs_of_nonneg (pow_nonneg hR _)]
      apply (le_div_iff₀ (pow_pos hR0 5)).2
      rw [hroot] at hΔ
      simpa only [mul_assoc,mul_left_comm,mul_comm] using hΔ
    have h:=sevenNormalizedOuter_sufficient hrows z (z 42/22) (z 41)
      (z 39-20*(z 42/22)*z 41) hγz hsmallz hΔz h42z hslot
    rw [sevenRawPhysicalMonomial_eq z (sevenOriginalNormalize_top R y hTop)] at h
    exact sevenRawMonomial_computes_dilate R hR0.ne' y h

/-- Actual complement of the original high residual set, for gamma≠0,
is included in the seven-product evaluation region. This is the exact
physical complement used by the independently verified integration. -/
theorem sevenOriginalOutsideTKBad_computes (hrows:SevenMode0AllRows)
    (cert:∀ i:Fin 10,SevenCentralCheckedBox i)
    (R:ℝ) (y:ℕ→ℝ) (hR:0≤R) (hTop:y 44=1 ∧ y 43=0)
    (hγ:y 41≠0) (h42:|y 42|≤R^2) (hy:∀ j∈slots,|y j|≤R^(44-j))
    (hbad:![(y 41),(y 39)]∉sevenTKBad R (20*(y 42/22))):
    Computes (inputs ℝ) 7 (sevenRawMonomial y):=by
  apply sevenOriginalSufficiency hrows cert R y hR hTop hγ h42 hy
  by_contra! hn
  apply hbad
  exact ⟨by simpa using hγ,by simpa using hn.1,by simpa using hn.2⟩

#print axioms sevenOriginalSufficiency
#print axioms sevenOriginalOutsideTKBad_computes
end
end ChapterSixVolume
end
