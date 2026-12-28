import Ch10Closure.ODModelMap
import Ch10Closure.ODResidualFinal
import Ch10Closure.ODBoxFinal
namespace Ch10Closure.OneDirection
open Polynomial Ch10Closure.PromotionFullRank Ch10Closure.PairGuardsExact
noncomputable section
set_option maxRecDepth 60000
 def realCenter : List ℝ:=center.map (Rat.castHom ℝ)
 def realTarget (x:List ℝ) : ℝ[X]:=toPoly (odY x (1/2))
 def realF (x:List ℝ) : ℝ[X]:=toPoly (odF x (1/2))
 def realG (x:List ℝ) : ℝ[X]:=toPoly (odG x (1/2))
 theorem realCenter_in_box : OriginalBox realCenter := by
  refine ⟨?_,?_⟩
  · rw [realCenter,List.length_map];rfl
  · intro i hi
    rw [realCenter,od_map_get]
    change |((center.getD i 0:ℚ):ℝ)-((center.getD i 0:ℚ):ℝ)|≤1/2^100
    rw [sub_self,abs_zero]
    positivity
 theorem realTarget_center : realTarget realCenter=(toPoly (odY center (1/2))).map (Rat.castHom ℝ) := by
  rw [od_toPoly_map,od_map_Y]
  have h : (Rat.castHom ℝ) (1/2)=(1/2:ℝ) := by norm_num
  rw [h];rfl
 theorem original_model_residual (i:Fin 43) :
  |∑ j:Fin 43, (((BQ i).getD j.val 0:ℚ):ℝ)*(realTarget realCenter).coeff j.val| < (1:ℝ)/2^180 := by
  rw [realTarget_center];exact original_residual_real i
 theorem original_FG_product (x:List ℝ) :
    realTarget x=realF x * realG x +(odSlice x 37 6 |>.zip (odV x (1/2))).foldl (fun a p=>a+C p.1*toPoly p.2) 0 := odY_poly x (1/2)
 theorem original_head_coeff (x:List ℝ) (i:Nat) (hi:i<12) :
   (rFH x).getD i 0=(realF x).coeff (24-i) ∧
   (rGHead x).getD i 0=(realG x).coeff (20-i) := by
  simp [rFH,rGHead,rHead,realF,realG,toPoly_listCoeff,listCoeff,hi]
 theorem published_seed_literal_extensions : OriginalBox realCenter ∧
  (∀ i:Fin 43, |∑ j:Fin 43, (((BQ i).getD j.val 0:ℚ):ℝ)*(realTarget realCenter).coeff j.val| < (1:ℝ)/2^180) ∧
  (∀ x:List ℝ, OriginalBox x →
    let l:=rHeadVals x
    let α:=rAlpha l
    let β:=rBeta l
    let Q:=rq α β
    (9/10:ℝ) < |rThird l| ∧ (12/100:ℝ) < |rAt l 5| ∧ (6/100:ℝ) < |rAt l 6| ∧
      (4/10000:ℝ) < |rDet l α β (rK (rGHead x) Q) (rM (rGHead x) Q)|) :=
   ⟨realCenter_in_box,original_model_residual,original_box_guards⟩
#print axioms published_seed_literal_extensions
end
end Ch10Closure.OneDirection
