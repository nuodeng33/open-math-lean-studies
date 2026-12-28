import Ch10Closure.IBGuardCert
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
namespace Ch10Closure.OneDirection
open ChapterSixVolume Ch10Closure.PairGuardsExact
noncomputable section
set_option exponentiation.threshold 512
 def OriginalBox (x:List ℝ):Prop := x.length=43 ∧ ∀ i:Nat,i<43→|x.getD i 0-((center.getD i 0:ℚ):ℝ)|≤1/2^100
 theorem box_endpoints_q (i:Fin 43) :
   (((originalBoxI.getD i.val iz).lo:ℤ):ℚ)=(scaleI:ℚ)*center.getD i.val 0-2^284 ∧
   (((originalBoxI.getD i.val iz).hi:ℤ):ℚ)=(scaleI:ℚ)*center.getD i.val 0+2^284 := by
  fin_cases i <;> decide +kernel
 theorem original_box_sound {x:List ℝ} (h:OriginalBox x):LH originalBoxI x:=by
  refine List.forall₂_of_length_eq_of_get (originalBoxI_length.trans h.1.symm) ?_
  intro i hi hx
  have hi43:i<43:=by simpa only [originalBoxI_length] using hi
  rw [←List.getD_eq_get originalBoxI iz ⟨i,hi⟩,←List.getD_eq_get x 0 ⟨i,hx⟩]
  obtain ⟨hl,hu⟩:=box_endpoints_q ⟨i,hi43⟩
  have hl':(((originalBoxI.getD i iz).lo:ℤ):ℝ)=(scaleI:ℝ)*((center.getD i 0:ℚ):ℝ)-2^284:=by exact_mod_cast hl
  have hu':(((originalBoxI.getD i iz).hi:ℤ):ℝ)=(scaleI:ℝ)*((center.getD i 0:ℚ):ℝ)+2^284:=by exact_mod_cast hu
  have hs:0≤(scaleI:ℝ):=by exact_mod_cast scaleI_pos.le
  have hR:(scaleI:ℝ)*(1/2^100)=2^284:=by norm_num [scaleI]
  have hh:=abs_le.mp (h.2 i hi43)
  have h1:=mul_le_mul_of_nonneg_left hh.1 hs
  have h2:=mul_le_mul_of_nonneg_left hh.2 hs
  unfold SH DyadicIvl.Holds
  rw [hl',hu']
  constructor <;> nlinarith only [h1,h2,hR]
 theorem original_box_guards (x:List ℝ) (hx:OriginalBox x) :
    let l:=rHeadVals x
    let α:=rAlpha l
    let β:=rBeta l
    let Q:=rq α β
    (9/10:ℝ) < |rThird l| ∧ (12/100:ℝ) < |rAt l 5| ∧ (6/100:ℝ) < |rAt l 6| ∧
      (4/10000:ℝ) < |rDet l α β (rK (rGHead x) Q) (rM (rGHead x) Q)| := by
  let l:=rHeadVals x
  have hbox:=original_box_sound hx
  have hhead:=iHeadVals_sound hbox
  rw [ibHeadVals_eq] at hhead
  change LH ibHeadVals l at hhead
  have ha2:SH iAA (2*rAt l 5):=by simpa [iAA,two_mul] using DyadicIvl.add_holds (iAt_sound hhead 5) (iAt_sound hhead 5)
  have hb2:SH iBB (2*rAt l 6):=by simpa [iBB,two_mul] using DyadicIvl.add_holds (iAt_sound hhead 6) (iAt_sound hhead 6)
  obtain ⟨a1,a2,a3,a4,a5⟩:=invA_checked
  obtain ⟨b1,b2,b3,b4,b5⟩:=invB_checked
  have hIA:=invPos_sound ha2 a1 a2 a3 a4 a5
  have hIB:=invNeg_sound hb2 b1 b2 b3 b4 b5
  have ha:=alpha_sound hhead hIB
  have hb:=beta_sound hhead hIA
  have hq:=iq_sound ha hb
  rw [ibQ_eq] at hq
  have hg:=iGHead_sound hbox
  rw [ibGHead_eq] at hg
  have hk:=iK_sound hg hq
  rw [ibK_eq] at hk
  have hm:=iM_sound hg hq
  rw [ibM_eq] at hm
  have hd:=iDet_sound hhead ha hb hk hm
  rw [ibDet_eq] at hd
  exact ⟨abs_margin (iThird_sound hhead) (by decide) guard_checked,abs_margin (iAt_sound hhead 5) (by decide) A_checked,abs_margin (iAt_sound hhead 6) (by decide) B_checked,abs_margin hd (by decide) det_checked⟩
#print axioms original_box_guards
end
end Ch10Closure.OneDirection
