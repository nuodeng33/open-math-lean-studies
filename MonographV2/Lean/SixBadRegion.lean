import SixBadSection
import SixGammaLaw
open MeasureTheory Set
open scoped ENNReal
set_option maxHeartbeats 2000000
namespace ChapterSixVolume
noncomputable section

theorem sixRadius_joint_measurable :
    Measurable (fun p : ℝ×SixData=>sixRadius p.1 p.2) := by
  unfold sixRadius
  apply Measurable.max
  · convert Finset.measurable_sup' (s:=Finset.univ) Finset.univ_nonempty
      (f:=fun (i:Fin 13) (p:ℝ×SixData)=>|p.2.1 i|^(((i.val+1:ℕ):ℝ)⁻¹))
      (fun i _ => (Real.continuous_rpow_const (by positivity)).measurable.comp (by fun_prop)) using 1
    funext p; rw [Finset.sup'_apply]
  · convert Finset.measurable_sup' (s:=Finset.univ) Finset.univ_nonempty
      (f:=fun (i:Fin 11) (p:ℝ×SixData)=>(|p.2.2 i|/p.1)^(((i.val+3:ℕ):ℝ)⁻¹))
      (fun i _ => (Real.continuous_rpow_const (by positivity)).measurable.comp (by fun_prop)) using 1
    funext p; rw [Finset.sup'_apply]

abbrev SixFullData := (ℝ×SixData)×(ℝ×ℝ)
def sixRegionLaw : Measure SixFullData :=
  (unitLaw.prod sixDataLaw).prod (unitLaw.prod unitLaw)
def sixBadRegion : Set SixFullData := {p | p.2∈sixBadPair p.1.1 p.1.2}

attribute [local irreducible] sixRadius

theorem sixBadRegion_measurable : MeasurableSet sixBadRegion := by
  let g : SixFullData → ℝ := fun p => |p.1.1|
  let t : SixFullData → ℝ := fun p => 50 * g p
  let r : SixFullData → ℝ := fun p => sixRadius (t p) p.1.2
  have hg : Measurable g := by unfold g; fun_prop
  have ht : Measurable t := measurable_const.mul hg
  have hp : Measurable (fun p : SixFullData => (t p,p.1.2)) := by fun_prop
  have hr : Measurable r := sixRadius_joint_measurable.comp hp
  have hpw : Measurable (fun p => t p ^ (2 / 3 : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num)).measurable.comp ht
  have hd : Measurable (fun p : SixFullData => |actualDelta p.1.1 (p.1.2.1 0) p.2.1|) := by
    unfold actualDelta
    fun_prop
  have hl : Measurable (fun p : SixFullData =>
      |actualLambda p.1.1 (p.1.2.1 0) p.2.1 p.2.2|) := by
    unfold actualLambda actualDelta
    fun_prop
  have hdb : Measurable (fun p => (19 / 3) * g p * r p / (68 / 5)) := by fun_prop
  have hlb : Measurable (fun p => 57^2 * g p * (r p / (68 / 5))^2) := by fun_prop
  have h0 : Measurable (fun _ : SixFullData => (0:ℝ)) := measurable_const
  have h1 : Measurable (fun _ : SixFullData => (1:ℝ)) := measurable_const
  exact (measurableSet_lt h0 hg).inter ((measurableSet_lt ht h1).inter
    ((measurableSet_lt hpw hr).inter
      ((measurableSet_le hd hdb).inter (measurableSet_le hl hlb))))

def sixMomentKernel (t : ℝ) : ℝ≥0∞ :=
    (∫⁻ z in {z | t^(2/3:ℝ)<sixRadius t z}, ENNReal.ofReal ((sixRadius t z)^3) ∂sixDataLaw)

theorem sixMomentKernel_measurable : Measurable sixMomentKernel := by
  let f := fun p : ℝ×SixData => if p.1^(2/3:ℝ)<sixRadius p.1 p.2 then
       ENNReal.ofReal ((sixRadius p.1 p.2)^3) else 0
  have hf : Measurable f := by
    unfold f
    apply Measurable.ite (measurableSet_lt (by fun_prop) sixRadius_joint_measurable)
      (Measurable.ennreal_ofReal (sixRadius_joint_measurable.pow_const 3)) measurable_const
  have h := hf.lintegral_prod_right' (ν:=sixDataLaw)
  convert h using 1
  funext t
  unfold sixMomentKernel
  rw [←lintegral_indicator (measurableSet_lt measurable_const (sixRadius_continuous t).measurable)]
  rfl

/-- The actual 27 active coordinates' exceptional region, with exact
Fubini and the t=50|gamma| signed uniform push-forward. The four free
readouts are not counted in this probability; their factor is one. -/
theorem sixBadRegion_probability :
    sixRegionLaw sixBadRegion ≤
      ENNReal.ofReal (57^3/(9*(68/5)^3*50^3):ℝ) *
        (∫⁻ t in Ioo (0:ℝ) 1, ENNReal.ofReal (t^2)*sixMomentKernel t) := by
  unfold sixRegionLaw
  rw [Measure.prod_apply sixBadRegion_measurable]
  have hsec (p : ℝ×SixData) :
     Prod.mk p ⁻¹' sixBadRegion = sixBadPair p.1 p.2 := rfl
  simp_rw [hsec]
  let c : ℝ := 57^3/(9*(68/5)^3*50^2)
  let f := fun t:ℝ => if 0<t ∧ t<1 then ENNReal.ofReal c*ENNReal.ofReal (t^2)*sixMomentKernel t else 0
  have hf : Measurable f := by
    unfold f
    change Measurable (fun t:ℝ => if t∈Ioo (0:ℝ) 1 then ENNReal.ofReal c*ENNReal.ofReal (t^2)*sixMomentKernel t else 0)
    apply Measurable.ite measurableSet_Ioo
    · have hc : Measurable (fun _ : ℝ => ENNReal.ofReal c) := measurable_const
      have ht : Measurable (fun t : ℝ => ENNReal.ofReal (t^2)) := by fun_prop
      exact (hc.mul ht).mul sixMomentKernel_measurable
    · exact measurable_const
  have hbound :
    (∫⁻ p, (unitLaw.prod unitLaw) (sixBadPair p.1 p.2) ∂unitLaw.prod sixDataLaw) ≤
      ∫⁻ gamma, f (50*|gamma|) ∂unitLaw := by
    have hm : Measurable (fun p:ℝ×SixData => (unitLaw.prod unitLaw) (sixBadPair p.1 p.2)) := by
      simpa only [hsec] using (measurable_measure_prodMk_left (ν:=unitLaw.prod unitLaw) sixBadRegion_measurable)
    rw [lintegral_prod _ hm.aemeasurable]
    apply lintegral_mono
    intro gamma
    calc
      _ ≤ ∫⁻ z, if 0 < |gamma| ∧ 50*|gamma| < 1 ∧
          (50*|gamma|)^(2/3:ℝ)<sixRadius (50*|gamma|) z then
          ENNReal.ofReal ((57^3/(9*(68/5)^3):ℝ)*|gamma| ^2*(sixRadius (50*|gamma|) z)^3)
          else 0 ∂sixDataLaw := lintegral_mono (sixBadPair_bound gamma)
      _ = _ := by
        unfold f sixMomentKernel
        dsimp only
        by_cases hg : 0 < 50*|gamma| ∧ 50*|gamma| < 1
        · rw [ite_eq_left hg]
          have hγ : 0 < |gamma| := by linarith [hg.1]
          have hc : 0 ≤ c := by unfold c; positivity
          have hct : 0 ≤ c * (50*|gamma|)^2 := mul_nonneg hc (sq_nonneg _)
          have he : (fun z:SixData => if 0 < |gamma| ∧ 50*|gamma| < 1 ∧
              (50*|gamma|)^(2/3:ℝ)<sixRadius (50*|gamma|) z then
              ENNReal.ofReal ((57^3/(9*(68/5)^3):ℝ)*|gamma| ^2*(sixRadius (50*|gamma|) z)^3)
              else 0) =
              fun z => (ENNReal.ofReal c*ENNReal.ofReal ((50*|gamma|)^2))*
                ({z : SixData | (50*|gamma|)^(2/3:ℝ)<sixRadius (50*|gamma|) z}).indicator
                  (fun z=>ENNReal.ofReal ((sixRadius (50*|gamma|) z)^3)) z := by
            funext z
            by_cases hz : (50*|gamma|)^(2/3:ℝ)<sixRadius (50*|gamma|) z
            · simp only [hγ,hg.2,hz,and_self,ite_true,Set.indicator,mem_ofPred_eq]
              rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul hct]
              congr 1
              unfold c
              ring
            · simp [hz]
          rw [he,lintegral_const_mul'',lintegral_indicator (measurableSet_lt measurable_const (sixRadius_continuous _).measurable)]
          exact ((sixRadius_continuous _).measurable.pow_const 3).ennreal_ofReal.indicator
            (measurableSet_lt measurable_const (sixRadius_continuous _).measurable) |>.aemeasurable
        · rw [ite_eq_right hg]
          have hfalse (z : SixData) : ¬(0 < |gamma| ∧ 50*|gamma| < 1 ∧
              (50*|gamma|)^(2/3:ℝ)<sixRadius (50*|gamma|) z) := by
            rintro ⟨h1,h2,_⟩
            exact hg ⟨by positivity,h2⟩
          refine Eq.trans ?_ (lintegral_zero (μ := sixDataLaw))
          apply lintegral_congr_ae
          exact Filter.Eventually.of_forall fun z => ite_eq_right (hfalse z)
  refine hbound.trans_eq ?_
  rw [←lintegral_map hf (by fun_prop),gammaLaw_map,lintegral_smul_measure]
  have he : (∫⁻ t in Icc (0:ℝ) 50, f t) =
      ENNReal.ofReal c*(∫⁻ t in Ioo (0:ℝ) 1, ENNReal.ofReal (t^2)*sixMomentKernel t) := by
    have h : (fun t => f t) = fun t =>
        ENNReal.ofReal c*(Ioo (0:ℝ) 1).indicator
          (fun t=>ENNReal.ofReal (t^2)*sixMomentKernel t) t := by
      funext t
      by_cases ht : t∈Ioo (0:ℝ) 1
      · simp [f,ht.1,ht.2,ht,mul_assoc]
      · have h' : ¬(0<t ∧ t<1) := ht
        simp [f,h',ht]
    rw [h,lintegral_const_mul'',lintegral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (by intro t ht; exact ⟨ht.1.le,by linarith [ht.2]⟩)]
    exact ((by fun_prop : Measurable (fun t:ℝ=>ENNReal.ofReal (t^2))).mul sixMomentKernel_measurable).indicator
      measurableSet_Ioo |>.aemeasurable
  rw [he,smul_eq_mul,←mul_assoc]
  have h50 : (1/50 : ℝ≥0∞) = ENNReal.ofReal (1/50 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have hpos : (0:ℝ) ≤ 1/50 := by norm_num
  rw [h50, ← ENNReal.ofReal_mul hpos, show 1/50*c =
    (57^3/(9*(68/5)^3*50^3) : ℝ) by unfold c; ring]

#print axioms sixBadRegion_probability
end
end ChapterSixVolume
