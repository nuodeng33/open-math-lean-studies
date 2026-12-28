import Ch10Closure.IBGuardCert
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
namespace Ch10Closure.OneDirection
open ChapterSixVolume Ch10Closure.PairGuardsExact
noncomputable section
set_option exponentiation.threshold 512
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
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
 theorem pass_guard {r:ℝ} (h : SH (iThird ibHeadVals) r) : (9/10:ℝ) < |r| := by
  simpa only [Int.cast_ofNat] using abs_margin (a:=9) (b:=10) h (by decide) guard_checked
 theorem pass_A {r:ℝ} (h : SH (iAt ibHeadVals 5) r) : (12/100:ℝ) < |r| := by
  simpa only [Int.cast_ofNat] using abs_margin (a:=12) (b:=100) h (by decide) A_checked
 theorem pass_B {r:ℝ} (h : SH (iAt ibHeadVals 6) r) : (6/100:ℝ) < |r| := by
  simpa only [Int.cast_ofNat] using abs_margin (a:=6) (b:=100) h (by decide) B_checked
 theorem pass_det {r:ℝ} (h : SH ibDet r) : (4/10000:ℝ) < |r| := by
  simpa only [Int.cast_ofNat] using abs_margin (a:=4) (b:=10000) h (by decide) det_checked

 theorem invA_at (l : List ℝ) (hhead : LH ibHeadVals l) :
    SH inv2A (2*rAt l 5)⁻¹ := by
  have ha2:SH iAA (2*rAt l 5):=by
    rw [two_mul]
    exact DyadicIvl.add_holds (iAt_sound hhead 5) (iAt_sound hhead 5)
  exact invPos_sound (J:=inv2A) ha2 invA_checked.1 invA_checked.2.1 invA_checked.2.2.1
    invA_checked.2.2.2.1 invA_checked.2.2.2.2
 theorem invB_at (l : List ℝ) (hhead : LH ibHeadVals l) :
    SH inv2B (2*rAt l 6)⁻¹ := by
  have hb2:SH iBB (2*rAt l 6):=by
    rw [two_mul]
    exact DyadicIvl.add_holds (iAt_sound hhead 6) (iAt_sound hhead 6)
  exact invNeg_sound (J:=inv2B) hb2 invB_checked.1 invB_checked.2.1 invB_checked.2.2.1
    invB_checked.2.2.2.1 invB_checked.2.2.2.2
 theorem guard_Q_at (l : List ℝ) (hhead : LH ibHeadVals l) :
    LH ibQ (rq (rAlpha l) (rBeta l)) := by
  have hq := iq_sound (alpha_sound hhead (invB_at l hhead)) (beta_sound hhead (invA_at l hhead))
  exact Eq.mp (congrArg (fun I => LH I (rq (rAlpha l) (rBeta l))) ibQ_eq) hq

 theorem guard_det_at (l g:List ℝ) (hhead : LH ibHeadVals l) (hg : LH ibGHead g) :
    let Q := rq (rAlpha l) (rBeta l)
    SH ibDet (rDet l (rAlpha l) (rBeta l) (rK g Q) (rM g Q)) := by
  let Q := rq (rAlpha l) (rBeta l)
  have hq := guard_Q_at l hhead
  have hk := Eq.mp (congrArg (fun I => SH I (rK g Q)) ibK_eq) (iK_sound hg hq)
  have hm := Eq.mp (congrArg (fun I => SH I (rM g Q)) ibM_eq) (iM_sound hg hq)
  have hd := iDet_sound hhead (alpha_sound hhead (invB_at l hhead)) (beta_sound hhead (invA_at l hhead)) hk hm
  exact Eq.mp (congrArg (fun I => SH I (rDet l (rAlpha l) (rBeta l) (rK g Q) (rM g Q))) ibDet_eq) hd

 theorem pass_all {u v w r : ℝ} (a : SH (iThird ibHeadVals) u)
    (b : SH (iAt ibHeadVals 5) v) (c : SH (iAt ibHeadVals 6) w) (d : SH ibDet r) :
    (9/10:ℝ) < |u| ∧ (12/100:ℝ) < |v| ∧ (6/100:ℝ) < |w| ∧ (4/10000:ℝ) < |r| :=
  ⟨pass_guard a,pass_A b,pass_B c,pass_det d⟩
 theorem guards_at (l g: List ℝ) (hhead : LH ibHeadVals l) (hg : LH ibGHead g) :
    let α:=rAlpha l
    let β:=rBeta l
    let Q:=rq α β
    (9/10:ℝ) < |rThird l| ∧ (12/100:ℝ) < |rAt l 5| ∧ (6/100:ℝ) < |rAt l 6| ∧
      (4/10000:ℝ) < |rDet l α β (rK g Q) (rM g Q)| :=
  pass_all (iThird_sound hhead) (iAt_sound hhead 5) (iAt_sound hhead 6) (guard_det_at l g hhead hg)
 theorem original_box_guards (x:List ℝ) (hx:OriginalBox x) :
    let l:=rHeadVals x
    let α:=rAlpha l
    let β:=rBeta l
    let Q:=rq α β
    (9/10:ℝ) < |rThird l| ∧ (12/100:ℝ) < |rAt l 5| ∧ (6/100:ℝ) < |rAt l 6| ∧
      (4/10000:ℝ) < |rDet l α β (rK (rGHead x) Q) (rM (rGHead x) Q)| := by
  have hbox:=original_box_sound hx
  have hhead:=iHeadVals_sound hbox
  have hg:=iGHead_sound hbox
  rw [ibHeadVals_eq] at hhead
  rw [ibGHead_eq] at hg
  exact guards_at _ _ hhead hg
#print axioms original_box_guards
end
end Ch10Closure.OneDirection
