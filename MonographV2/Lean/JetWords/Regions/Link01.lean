import SevenOriginalRadialMixture
import SevenWeightedDirectionGrid
import SevenActualSignAverage
import SevenActualPhysicalLocalBound
import SevenDirectStageHelpers
import SevenHighBoundaryNull
import SevenCentralTranslationRows

-- SevenActualPhysicalChartBudget.lean
section
open MeasureTheory Set
open scoped ENNReal BigOperators Interval
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2300000
attribute [local irreducible] actualDirectionGridCost actualSevenFailureUpper actualKTotal

/-- The actual physical-chart upper mass: 1/2 comes from the exact 1/4
probability density of the two high coefficients times their Jacobian's
factor 2. The remaining R^8 and all original cells and anchor regions
are integrated, in the original normalized coefficient distribution. -/
def actualPhysicalChartBudget : ℝ≥0∞ :=
  (1/2:ℝ≥0∞)*∑ g:Fin 2,∑ d:Fin 2,∑ a:Fin 37,∑ b:Bool,
    ∫⁻ y in actualAnchorPartitionSet (a,b),
      ENNReal.ofReal ((anchorRadius (reindexedSevenWeight a) (sevenAnchorPermutation a y))^8)*
        actualDirectionGridCost (sevenSign g) (sevenSign d)
          (originalSignedDirection a (actualAnchorSign b)
            (normalizedTail (reindexedSevenWeight a) (sevenAnchorPermutation a y))) ∂cubeLaw (Fin 37)

private theorem actualSevenFailureUpper_nonneg (σ sγ sΔ:ℝ) :
    0≤actualSevenFailureUpper σ sγ sΔ := by
  unfold actualSevenFailureUpper
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro n _
  apply intervalIntegral.integral_nonneg (sevenTGrid_mono n)
  intro t _
  exact mul_nonneg (sq_nonneg t) (actualKTotal_range (n+1) σ sγ sΔ t).1

private theorem actualWeightedGrid_prefactor (sγ sΔ:ℝ) :
    (1/2:ℝ≥0∞)*(∑ a:Fin 37,ENNReal.ofReal ((originalSevenWeight a:ℝ)/820)*
      (∫⁻ z,actualDirectionGridCost sγ sΔ z ∂Measure.pi (originalAnchorLaw a))) =
      (1/4:ℝ≥0∞)*(ENNReal.ofReal (2/820:ℝ)*(∑ a:Fin 37,ENNReal.ofReal (originalSevenWeight a:ℝ)*
        (∫⁻ z,actualDirectionGridCost sγ sΔ z ∂Measure.pi (originalAnchorLaw a)))) := by
  have hfac:∀ a:Fin 37,ENNReal.ofReal ((originalSevenWeight a:ℝ)/820) =
      ENNReal.ofReal (1/820:ℝ)*ENNReal.ofReal (originalSevenWeight a:ℝ) := by
    intro a
    rw [←ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  simp_rw [hfac,mul_assoc]
  rw [←Finset.mul_sum,←mul_assoc,←mul_assoc]
  congr 1
  have hhalf : (1/2:ℝ≥0∞)=ENNReal.ofReal (1/2:ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]
    norm_num
  have hquarter : (1/4:ℝ≥0∞)=ENNReal.ofReal (1/4:ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4)]
    norm_num
  rw [hhalf,hquarter,←ENNReal.ofReal_mul (by norm_num),←ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- The complete transformed physical-chart budget is exactly the fair
average of all eight original sign-specific integrals. -/
theorem actualPhysicalChartBudget_eq : actualPhysicalChartBudget =
    ENNReal.ofReal ((1/8:ℝ)*∑ s:Fin 2,∑ g:Fin 2,∑ d:Fin 2,
      actualSevenFailureUpper (sevenSign s) (sevenSign g) (sevenSign d)) := by
  have hx : actualPhysicalChartBudget = ∑ g:Fin 2,∑ d:Fin 2,(1/2:ℝ≥0∞)*
      (∑ a:Fin 37,ENNReal.ofReal ((originalSevenWeight a:ℝ)/820)*
        (∫⁻ z,actualDirectionGridCost (sevenSign g) (sevenSign d) z ∂Measure.pi (originalAnchorLaw a))) := by
    unfold actualPhysicalChartBudget
    simp_rw [actualOriginalAnchor_radial_mixture _ _ (actualDirectionGridCost_measurable _ _)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    rw [Finset.mul_sum]
  rw [hx]
  simp_rw [actualWeightedGrid_prefactor,actualWeightedDirectionGrid_average]
  have hSum : ENNReal.ofReal (∑ s:Fin 2,∑ g:Fin 2,∑ d:Fin 2,
    actualSevenFailureUpper (sevenSign s) (sevenSign g) (sevenSign d)) =
       ∑ s:Fin 2,∑ g:Fin 2,∑ d:Fin 2,
         ENNReal.ofReal (actualSevenFailureUpper (sevenSign s) (sevenSign g) (sevenSign d)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg
      (fun _ _=>actualSevenFailureUpper_nonneg _ _ _)))]
    apply Finset.sum_congr rfl
    intro s _
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>actualSevenFailureUpper_nonneg _ _ _))]
    apply Finset.sum_congr rfl
    intro g _
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>actualSevenFailureUpper_nonneg _ _ _)]
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/8),hSum]
  simp only [Fin.sum_univ_two,sevenSign,ite_true,one_ne_zero,ite_false]
  have hhalf : (1/2:ℝ≥0∞)=ENNReal.ofReal (1/2:ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]
    norm_num
  have hquarter : (1/4:ℝ≥0∞)=ENNReal.ofReal (1/4:ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4)]
    norm_num
  have hc : (1/4:ℝ≥0∞)*(1/2:ℝ≥0∞)=ENNReal.ofReal (1/8:ℝ) := by
    rw [hquarter,hhalf,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/4)]
    norm_num
  simp_rw [←mul_assoc,hc,←mul_add]
  congr 1
  ac_rfl

/-- The exact, fully integrated transformed physical probability upper
budget is STRICTLY below the original reported 0.017278. -/
theorem actualPhysicalChartBudget_strict : actualPhysicalChartBudget < ENNReal.ofReal (17278/1000000:ℝ) := by
  rw [actualPhysicalChartBudget_eq]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<17278/1000000)).2
    actualSevenFailureUpper_average_strict

#print axioms actualPhysicalChartBudget_eq
#print axioms actualPhysicalChartBudget_strict
end
end ChapterSixVolume
end

-- SevenPhysicalHighLocalBound.lean
section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2300000
attribute [local irreducible] actualTKCellFamilyIndicator actualDirectionGridCost

/-- Per physical original normalized direction, the true residual high
pair has probability at most R^8/2 times the actual sum of four signed
direction grid costs. The local condition is stated on the literal
physical chart, so later real circuit existence is not silently assumed. -/
theorem sevenHighBad_onActualDirection_upper (R c:ℝ) (hR:0<R) (z:Fin 37→ℝ)
    (f:(Fin 2→ℝ)→ℝ≥0∞) (hf:Measurable f)
    (hF:∀ g d:Fin 2,∀ n∈Finset.range 24,∀ k∈Finset.range 288,
      ∀ t∈Ioc (sevenTGrid n) (sevenTGrid (n+1)),
      ∀ κ∈Ioc (sevenKGrid k) (sevenKGrid (k+1)),
        f (sevenTKChart R c (sevenSign g) (sevenSign d) ![t,κ]) ≤
          actualTKCellFamilyIndicator n k (sevenSign g) (sevenSign d) ((t,κ),z)) :
    (∫⁻ y in sevenTKBad R c,f y ∂cubeLaw (Fin 2)) ≤
      ENNReal.ofReal (R^8/2)*∑ g:Fin 2,∑ d:Fin 2,
        actualDirectionGridCost (sevenSign g) (sevenSign d) z := by
  have hbound(g d:Fin 2) : (∫⁻ x in sevenTKOuterDomain,
      ENNReal.ofReal (2*R^8*(x 0)^2)*f (sevenTKChart R c (sevenSign g) (sevenSign d) x)) ≤
        ENNReal.ofReal (2*R^8)*actualDirectionGridCost (sevenSign g) (sevenSign d) z := by
    let F:ℝ→ℝ→ℝ≥0∞:=fun t κ=>f (sevenTKChart R c (sevenSign g) (sevenSign d) ![t,κ])
    have hc:Measurable (sevenTKChart R c (sevenSign g) (sevenSign d)) :=
      (continuous_iff_continuousAt.mpr (fun x=>(sevenTK_hasFDerivAt R c (sevenSign g) (sevenSign d) x).continuousAt)).measurable
    have hp:Measurable (fun p:ℝ×ℝ=> (![p.1,p.2] : Fin 2→ℝ)) := by
      apply Measurable.of_eval
      intro i
      fin_cases i
      · exact measurable_fst
      · exact measurable_snd
    have hfm:Measurable (fun p:ℝ×ℝ=>F p.1 p.2):=hf.comp (hc.comp hp)
    have he:∀ x:Fin 2→ℝ, (![x 0,x 1]:Fin 2→ℝ)=x := by
      intro x
      funext i
      fin_cases i <;> rfl
    have hh : (fun x:Fin 2→ℝ=>ENNReal.ofReal (2*R^8*(x 0)^2)*
       f (sevenTKChart R c (sevenSign g) (sevenSign d) x)) =
      fun x=>ENNReal.ofReal (2*R^8)* (ENNReal.ofReal ((x 0)^2)*F (x 0) (x 1)) := by
      funext x
      unfold F
      rw [he,ENNReal.ofReal_mul (by positivity : (0:ℝ)≤2*R^8),mul_assoc]
    rw [hh,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hm:Measurable (fun p:ℝ×ℝ=>ENNReal.ofReal (p.1^2)*F p.1 p.2) :=
      (measurable_fst.pow_const _).ennreal_ofReal.mul hfm
    rw [sevenTKOuter_lintegral_product (fun (t κ:ℝ) => ENNReal.ofReal (t^2)*F t κ) hm]
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (actualDirectionGridCost_dominates (sevenSign g) (sevenSign d) z F (hF g d)) _
  apply (sevenHighBad_probability_upper R c hR f).trans
  have hh := Finset.sum_le_sum (fun g (_ : g∈(Finset.univ:Finset (Fin 2)))=>
    Finset.sum_le_sum (fun d (_ : d∈(Finset.univ:Finset (Fin 2)))=>hbound g d))
  apply le_trans (mul_le_mul_right hh (4:ℝ≥0∞)⁻¹)
  have he: (∑ g:Fin 2,∑ d:Fin 2,ENNReal.ofReal (2*R^8)*actualDirectionGridCost (sevenSign g) (sevenSign d) z) =
    ENNReal.ofReal (2*R^8)*(∑ g:Fin 2,∑ d:Fin 2,actualDirectionGridCost (sevenSign g) (sevenSign d) z) := by
    simp only [Finset.mul_sum]
  rw [he,←mul_assoc]
  have hquarter : (4:ℝ≥0∞)⁻¹=ENNReal.ofReal (1/4:ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4)]
    norm_num [div_eq_mul_inv]
  rw [hquarter,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/4)]
  rw [show (1/4:ℝ)*(2*R^8) = R^8/2 by ring]

#print axioms sevenHighBad_onActualDirection_upper
end
end ChapterSixVolume
end

-- SevenCentralSlotSum.lean
section
open scoped BigOperators
namespace ChapterSixVolume
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

/-- The literal 36 source slots are exactly the 18 retained even rows
2j (j=3..20) and the 18 retained odd rows 2j+1 (j=1..18). -/
theorem sevenGraphActiveIndex_injective:Function.Injective sevenGraphActiveIndex:=by
  decide +kernel

theorem sevenGraphActiveIndex_cases (k:Fin 36):
    (sevenGraphActiveIndex k%2=0 ∧ 3 ≤ sevenGraphActiveIndex k/2 ∧
      sevenGraphActiveIndex k/2 ≤ 20)∨
    (sevenGraphActiveIndex k%2=1 ∧ 1 ≤ sevenGraphActiveIndex k/2 ∧
      sevenGraphActiveIndex k/2 ≤ 18):=by
  fin_cases k <;> decide +kernel

theorem sevenGraphActiveIndex_image :
    Finset.univ.image sevenGraphActiveIndex=
      (Finset.Icc (3:ℕ) 20).image (fun i=>2*i) ∪
      (Finset.Icc (1:ℕ) 18).image (fun i=>2*i+1):=by
  decide +kernel

theorem sevenGraphActiveIndex_sum (f:ℕ → ℝ):
    (∑ k:Fin 36,f (sevenGraphActiveIndex k))=
      (∑ i∈Finset.Icc (3:ℕ) 20,f (2*i))+
      ∑ i∈Finset.Icc (1:ℕ) 18,f (2*i+1):=by
  rw [←Finset.sum_image sevenGraphActiveIndex_injective.injOn,
    sevenGraphActiveIndex_image]
  rw [Finset.sum_union]
  · rw [Finset.sum_image (show Function.Injective (fun i:ℕ=>2*i) from by
        intro a b h; change 2*a=2*b at h; omega).injOn,
      Finset.sum_image (show Function.Injective (fun i:ℕ=>2*i+1) from by
        intro a b h; change 2*a+1=2*b+1 at h; omega).injOn]
  · refine Finset.disjoint_left.mpr ?_
    intro k hk hm
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp hk
    obtain ⟨j,_,hj⟩:=Finset.mem_image.mp hm
    omega

#print axioms sevenGraphActiveIndex_sum
end ChapterSixVolume
end

-- SevenPhysicalHighSupport.lean
section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 1700000

theorem sevenTKBad_measurable (R c:ℝ) : MeasurableSet (sevenTKBad R c) := by
  change MeasurableSet ({y:Fin 2→ℝ | y 0=0}ᶜ ∩
    ({y:Fin 2→ℝ | 2 * |y 0| < R^3} ∩
     {y:Fin 2→ℝ | |y 1-c*y 0| < (1/10:ℝ) * Real.sqrt (|y 0| * R^7)}))
  have h0 : Measurable (fun y : Fin 2→ℝ => y 0) := measurable_pi_apply 0
  have h1 : Measurable (fun y : Fin 2→ℝ => y 1) := measurable_pi_apply 1
  have h2 : Measurable (fun y : Fin 2→ℝ => 2 * |y 0|) := (continuous_abs.measurable.comp h0).const_mul _
  have h3 : Measurable (fun y : Fin 2→ℝ => |y 1-c*y 0|) := continuous_abs.measurable.comp (h1.sub (h0.const_mul c))
  have h4 : Measurable (fun y : Fin 2→ℝ => (1/10:ℝ) * Real.sqrt (|y 0| * R^7)) :=
    (Real.continuous_sqrt.measurable.comp ((continuous_abs.measurable.comp h0).mul_const _)).const_mul _
  exact (measurableSet_eq_fun h0 measurable_const).compl.inter
    ((measurableSet_lt h2 measurable_const).inter (measurableSet_lt h3 h4))

/-- Outside the original residual region, a certified circuit success
makes the physical failure indicator zero, apart from null high axes.
Their measure is proved, not assumed. -/
theorem sevenHigh_failure_restrict (R c:ℝ) (f:(Fin 2→ℝ)→ℝ≥0∞)
    (hs:∀ y, y∉sevenTKBad R c → ¬(y 0=0∨y 1=c*y 0) → f y=0) :
    (∫⁻ y,f y ∂cubeLaw (Fin 2)) = ∫⁻ y in sevenTKBad R c,f y ∂cubeLaw (Fin 2) := by
  rw [←lintegral_indicator (sevenTKBad_measurable R c)]
  apply lintegral_congr_ae
  have hae:∀ᵐ y ∂cubeLaw (Fin 2), ¬(y 0=0∨y 1=c*y 0) := by
    rw [ae_iff]
    simpa only [not_not] using sevenHighBoundary_null c
  filter_upwards [hae] with y hy
  by_cases h:y∈sevenTKBad R c
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h]
    exact hs y h hy

/-- Bound on the whole physical high-coordinate probability cube, using
only the explicitly stated local circuit-failure domination and the
actual large-cone success condition outside the residual. -/
theorem sevenHigh_whole_probability_bound (R c:ℝ) (hR:0<R) (z:Fin 37→ℝ)
    (f:(Fin 2→ℝ)→ℝ≥0∞) (hf:Measurable f)
    (hs:∀ y, y∉sevenTKBad R c → ¬(y 0=0∨y 1=c*y 0) → f y=0)
    (hF:∀ g d:Fin 2,∀ n∈Finset.range 24,∀ k∈Finset.range 288,
      ∀ t∈Ioc (sevenTGrid n) (sevenTGrid (n+1)),
      ∀ κ∈Ioc (sevenKGrid k) (sevenKGrid (k+1)),
        f (sevenTKChart R c (sevenSign g) (sevenSign d) ![t,κ]) ≤
          actualTKCellFamilyIndicator n k (sevenSign g) (sevenSign d) ((t,κ),z)) :
    (∫⁻ y,f y ∂cubeLaw (Fin 2)) ≤ ENNReal.ofReal (R^8/2)*∑ g:Fin 2,∑ d:Fin 2,
        actualDirectionGridCost (sevenSign g) (sevenSign d) z := by
  rw [sevenHigh_failure_restrict R c f hs]
  exact sevenHighBad_onActualDirection_upper R c hR z f hf hF

#print axioms sevenTKBad_measurable
#print axioms sevenHigh_failure_restrict
#print axioms sevenHigh_whole_probability_bound
end
end ChapterSixVolume
end

-- SevenCentralTransform.lean
section
open Polynomial
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def sevenCentralSlotShift (r:ℝ) (k l:ℕ):ℝ:=
  if k ≤ l ∧ k%2=l%2 then (Nat.choose (l/2) (k/2):ℝ)*r^((l-k)/2) else 0

def sevenCentralRhoColumn (r:ℝ) (k:ℕ):ℝ:=
  if k%2=0 then -462*(Nat.choose 20 (k/2):ℝ)*r^(21-k/2) else 0

def sevenCentralXiColumn (r:ℝ) (k:ℕ):ℝ:=
  if k%2=1 then (Nat.choose 19 (k/2):ℝ)*r^(19-k/2) else 0

/-- The literal transform(r) matrix of ADJOINT-CONE-44, using the
original rho,xi,descending-SLOTS external input order. -/
def sevenCentralF (r:ℝ):Matrix (Fin 38) (Fin 38) ℝ:=
  @Fin.addCases 2 36 (fun _=>Fin 38 → ℝ)
    (fun i j=>if j=Fin.castAdd 36 i then 1 else 0)
    (fun i=>@Fin.addCases 2 36 (fun _=>ℝ)
      (fun j=>if j=0 then sevenCentralRhoColumn r (sevenGraphActiveIndex i)
          else sevenCentralXiColumn r (sevenGraphActiveIndex i))
      (fun j=>sevenCentralSlotShift r (sevenGraphActiveIndex i) (sevenGraphActiveIndex j)))

def sevenCentralOmegaRow (r rho:ℝ) (E O:Polynomial ℝ) (k:ℕ):ℝ:=
  if k%2=0 then (taylor (-r) E).coeff (k/2)+(if k=40 then 462*r*rho else 0)
  else (taylor (-r) O).coeff (k/2)

def sevenCentralOmegaVec (r rho xi:ℝ) (E O:Polynomial ℝ):Fin 38 → ℝ:=
  @Fin.addCases 2 36 (fun _=>ℝ) (fun i=>if i=0 then rho else xi)
    (fun j=>sevenCentralOmegaRow r rho E O (sevenGraphActiveIndex j))

def sevenCentralThetaRow (E O:Polynomial ℝ) (k:ℕ):ℝ:=
  if k%2=0 then E.coeff (k/2) else O.coeff (k/2)

def sevenCentralThetaVec (rho xi:ℝ) (E O:Polynomial ℝ):Fin 38 → ℝ:=
  @Fin.addCases 2 36 (fun _=>ℝ) (fun i=>if i=0 then rho else xi)
    (fun j=>sevenCentralThetaRow E O (sevenGraphActiveIndex j))

theorem sevenCentralF_top (r rho xi:ℝ) (E O:Polynomial ℝ) (i:Fin 2):
    (sevenCentralF r).mulVec (sevenCentralOmegaVec r rho xi E O) (Fin.castAdd 36 i)=
      sevenCentralThetaVec rho xi E O (Fin.castAdd 36 i):=by
  unfold Matrix.mulVec dotProduct
  simp [sevenCentralF,sevenCentralOmegaVec,sevenCentralThetaVec]

theorem sevenCentralF_low (r rho xi:ℝ) (E O:Polynomial ℝ) (i:Fin 36):
    (sevenCentralF r).mulVec (sevenCentralOmegaVec r rho xi E O) (Fin.natAdd 2 i)=
      sevenCentralRhoColumn r (sevenGraphActiveIndex i)*rho+
      sevenCentralXiColumn r (sevenGraphActiveIndex i)*xi+
      ∑ j:Fin 36,sevenCentralSlotShift r (sevenGraphActiveIndex i) (sevenGraphActiveIndex j)*
        sevenCentralOmegaRow r rho E O (sevenGraphActiveIndex j):=by
  unfold Matrix.mulVec dotProduct
  rw [Fin.sum_univ_add (a:=2) (b:=36)]
  simp only [sevenCentralF,sevenCentralOmegaVec,Fin.addCases_right,Fin.addCases_left]
  rw [Fin.sum_univ_two]
  simp

theorem sevenCentralSlotShift_even_even (r:ℝ) (i j:ℕ):
    sevenCentralSlotShift r (2*i) (2*j)=(Nat.choose j i:ℝ)*r^(j-i):=by
  have hd:(2*j-2*i)/2=j-i:=by omega
  have hi:(2*i)/2=i:=by omega
  have hj:(2*j)/2=j:=by omega
  have hmi:(2*i)%2=0:=by omega
  have hmj:(2*j)%2=0:=by omega
  by_cases h:i ≤ j
  · have hp:2*i ≤ 2*j ∧ (2*i)%2=(2*j)%2:=⟨by omega,hmi.trans hmj.symm⟩
    rw [sevenCentralSlotShift,ite_eq_left hp,hi,hj,hd]
  · have hh:¬(2*i ≤ 2*j ∧ (2*i)%2=(2*j)%2):=by omega
    have hlt:j < i:=by omega
    rw [sevenCentralSlotShift,ite_eq_right hh,Nat.choose_eq_zero_of_lt hlt,Nat.cast_zero,zero_mul]

theorem sevenCentralSlotShift_odd_odd (r:ℝ) (i j:ℕ):
    sevenCentralSlotShift r (2*i+1) (2*j+1)=(Nat.choose j i:ℝ)*r^(j-i):=by
  have hd:(2*j+1-(2*i+1))/2=j-i:=by omega
  have hi:(2*i+1)/2=i:=by omega
  have hj:(2*j+1)/2=j:=by omega
  have hmi:(2*i+1)%2=1:=by omega
  have hmj:(2*j+1)%2=1:=by omega
  by_cases h:i ≤ j
  · have hp:2*i+1 ≤ 2*j+1 ∧ (2*i+1)%2=(2*j+1)%2:=⟨by omega,hmi.trans hmj.symm⟩
    rw [sevenCentralSlotShift,ite_eq_left hp,hi,hj,hd]
  · have hh:¬(2*i+1 ≤ 2*j+1 ∧ (2*i+1)%2=(2*j+1)%2):=by omega
    have hlt:j < i:=by omega
    rw [sevenCentralSlotShift,ite_eq_right hh,Nat.choose_eq_zero_of_lt hlt,Nat.cast_zero,zero_mul]

theorem sevenCentralSlotShift_even_odd (r:ℝ) (i j:ℕ):
    sevenCentralSlotShift r (2*i) (2*j+1)=0:=by
  simp [sevenCentralSlotShift]

theorem sevenCentralSlotShift_odd_even (r:ℝ) (i j:ℕ):
    sevenCentralSlotShift r (2*i+1) (2*j)=0:=by
  simp [sevenCentralSlotShift]

#print axioms sevenCentralF_low
#print axioms sevenCentralSlotShift_odd_odd
end
end ChapterSixVolume
end

-- SevenActualPhysicalFailureGlobalBound.lean
section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2600000
attribute [local irreducible] actualDirectionGridCost actualTKCellFamilyIndicator

/-- Original low-coordinate maximizing radius and physical signed direction. -/
def physicalAnchorRadius (a:Fin 37) (y:Fin 37→ℝ) : ℝ :=
  anchorRadius (reindexedSevenWeight a) (sevenAnchorPermutation a y)
def physicalAnchorDirection (a:Fin 37) (b:Bool) (y:Fin 37→ℝ) : Fin 37→ℝ :=
  originalSignedDirection a (actualAnchorSign b)
    (normalizedTail (reindexedSevenWeight a) (sevenAnchorPermutation a y))
def physicalAnchorShift (a:Fin 37) (b:Bool) (y:Fin 37→ℝ) : ℝ :=
  20*(physicalAnchorRadius a y)^2*((physicalAnchorDirection a b y) 0/22)

theorem physicalAnchorRadius_pos (a:Fin 37) (b:Bool) (y:Fin 37→ℝ)
    (hy:y∈actualAnchorPartitionSet (a,b)) : 0<physicalAnchorRadius a y := by
  change y∈originalAnchorRegion originalSevenWeight a (actualAnchorSign b) at hy
  rw [originalAnchorRegion_is_preimage] at hy
  exact Real.rpow_pos_of_pos hy.2.1 _

theorem physicalAnchorRadius_measurable (a:Fin 37) : Measurable (physicalAnchorRadius a) := by
  unfold physicalAnchorRadius anchorRadius
  fun_prop

theorem physicalAnchorDirection_measurable (a:Fin 37) (b:Bool) : Measurable (physicalAnchorDirection a b) := by
  have ht:Measurable (fun y:Fin 37→ℝ=>normalizedTail (reindexedSevenWeight a) (sevenAnchorPermutation a y)) := by
    apply Measurable.of_eval
    intro i
    unfold normalizedTail
    exact ((measurable_pi_apply i.succ).comp (sevenAnchorPermutation a).measurable).div
      ((physicalAnchorRadius_measurable a).pow_const _)
  exact (originalSignedDirection_measurable a (actualAnchorSign b)).comp ht

private theorem physicalAnchorCell_measurable (a:Fin 37) (b:Bool) (g d:Fin 2) : Measurable
    (fun y:Fin 37→ℝ=>ENNReal.ofReal ((physicalAnchorRadius a y)^8)*
      actualDirectionGridCost (sevenSign g) (sevenSign d) (physicalAnchorDirection a b y)) :=
  ((physicalAnchorRadius_measurable a).pow_const _).ennreal_ofReal.mul
    ((actualDirectionGridCost_measurable _ _).comp (physicalAnchorDirection_measurable a b))

private theorem actualAnchor_local_sum_integral (a:Fin 37) (b:Bool) :
    (∫⁻ y in actualAnchorPartitionSet (a,b),ENNReal.ofReal ((physicalAnchorRadius a y)^8/2)*
      ∑ g:Fin 2,∑ d:Fin 2,actualDirectionGridCost (sevenSign g) (sevenSign d)
        (physicalAnchorDirection a b y) ∂cubeLaw (Fin 37)) =
      (1/2:ℝ≥0∞)*∑ g:Fin 2,∑ d:Fin 2,
       ∫⁻ y in actualAnchorPartitionSet (a,b),ENNReal.ofReal ((physicalAnchorRadius a y)^8)*
        actualDirectionGridCost (sevenSign g) (sevenSign d) (physicalAnchorDirection a b y) ∂cubeLaw (Fin 37) := by
  have he:∀ y:Fin 37→ℝ, ENNReal.ofReal ((physicalAnchorRadius a y)^8/2)=
      (1/2:ℝ≥0∞)*ENNReal.ofReal ((physicalAnchorRadius a y)^8) := by
    intro y
    have hhalf : (1/2:ℝ≥0∞)=ENNReal.ofReal (1/2:ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]
      norm_num
    rw [hhalf,←ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  simp_rw [he,mul_assoc]
  rw [lintegral_const_mul' _ _ (by simp)]
  simp_rw [Finset.mul_sum]
  rw [lintegral_finsetSum _ (fun g _=>Finset.measurable_sum _ (fun d _=>physicalAnchorCell_measurable a b g d))]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [lintegral_finsetSum _ (fun d _=>physicalAnchorCell_measurable a b g d),Finset.mul_sum]

/-- Exact global original physical two-block probability bound. The only
remaining premises concern the actual circuit success outside the residual
region and local domination by each original certified prefix cell. No
numerical, Jacobian, boundary, sign or anchor premise is external. -/
theorem actualPhysicalFailureProbability_strict
    (f:(Fin 37→ℝ)→(Fin 2→ℝ)→ℝ≥0∞) (hf:∀ y,Measurable (f y))
    (hs:∀ a:Fin 37,∀ b:Bool,∀ y∈actualAnchorPartitionSet (a,b),∀ u,
      u∉sevenTKBad (physicalAnchorRadius a y) (physicalAnchorShift a b y) →
      ¬(u 0=0∨u 1=physicalAnchorShift a b y*u 0) → f y u=0)
    (hF:∀ a:Fin 37,∀ b:Bool,∀ y∈actualAnchorPartitionSet (a,b),∀ g d:Fin 2,
      ∀ n∈Finset.range 24,∀ k∈Finset.range 288,
      ∀ t∈Ioc (sevenTGrid n) (sevenTGrid (n+1)),∀ κ∈Ioc (sevenKGrid k) (sevenKGrid (k+1)),
        f y (sevenTKChart (physicalAnchorRadius a y) (physicalAnchorShift a b y)
          (sevenSign g) (sevenSign d) ![t,κ]) ≤
           actualTKCellFamilyIndicator n k (sevenSign g) (sevenSign d) ((t,κ),physicalAnchorDirection a b y)) :
    (∫⁻ y,∫⁻ u,f y u ∂cubeLaw (Fin 2) ∂cubeLaw (Fin 37)) < ENNReal.ofReal (17278/1000000:ℝ) := by
  apply lt_of_le_of_lt _ actualPhysicalChartBudget_strict
  rw [actualAnchorPartition_lintegral,Fintype.sum_prod_type]
  have hs' : (∑ a:Fin 37,∑ b:Bool,∫⁻ y in actualAnchorPartitionSet (a,b),
      ∫⁻ u,f y u ∂cubeLaw (Fin 2) ∂cubeLaw (Fin 37)) ≤
      ∑ a:Fin 37,∑ b:Bool,∫⁻ y in actualAnchorPartitionSet (a,b),
      ENNReal.ofReal ((physicalAnchorRadius a y)^8/2)*
      ∑ g:Fin 2,∑ d:Fin 2,actualDirectionGridCost (sevenSign g) (sevenSign d)
        (physicalAnchorDirection a b y) ∂cubeLaw (Fin 37) := by
    apply Finset.sum_le_sum
    intro a _
    apply Finset.sum_le_sum
    intro b _
    apply setLIntegral_mono' (originalAnchorRegion_measurable _ _ _)
    intro y hy
    exact sevenHigh_whole_probability_bound _ _ (physicalAnchorRadius_pos a b y hy) _ _ (hf y)
      (hs a b y hy) (hF a b y hy)
  apply hs'.trans
  simp_rw [actualAnchor_local_sum_integral]
  unfold actualPhysicalChartBudget physicalAnchorRadius physicalAnchorDirection
  let I : Fin 37→Bool→Fin 2→Fin 2→ℝ≥0∞ := fun a b g d=>
    ∫⁻ y in actualAnchorPartitionSet (a,b),
      ENNReal.ofReal ((anchorRadius (reindexedSevenWeight a) (sevenAnchorPermutation a y))^8)*
      actualDirectionGridCost (sevenSign g) (sevenSign d)
        (originalSignedDirection a (actualAnchorSign b) (normalizedTail (reindexedSevenWeight a) (sevenAnchorPermutation a y))) ∂cubeLaw (Fin 37)
  have he : (∑ a:Fin 37,∑ b:Bool,(1/2:ℝ≥0∞)*∑ g:Fin 2,∑ d:Fin 2,I a b g d)=
     (1/2:ℝ≥0∞)*∑ a:Fin 37,∑ b:Bool,∑ g:Fin 2,∑ d:Fin 2,I a b g d := by simp only [Finset.mul_sum]
  have hswap : (∑ a:Fin 37,∑ b:Bool,∑ g:Fin 2,∑ d:Fin 2,I a b g d)=
      ∑ g:Fin 2,∑ d:Fin 2,∑ a:Fin 37,∑ b:Bool,I a b g d := by
    calc
      _ = ∑ a:Fin 37,∑ g:Fin 2,∑ b:Bool,∑ d:Fin 2,I a b g d := by
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
      _ = ∑ g:Fin 2,∑ a:Fin 37,∑ b:Bool,∑ d:Fin 2,I a b g d := Finset.sum_comm
      _ = ∑ g:Fin 2,∑ a:Fin 37,∑ d:Fin 2,∑ b:Bool,I a b g d := by
        apply Finset.sum_congr rfl
        intro g _
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro g _
        exact Finset.sum_comm
  change (∑ a:Fin 37,∑ b:Bool,(1/2:ℝ≥0∞)*∑ g:Fin 2,∑ d:Fin 2,I a b g d)≤_
  rw [he,hswap]

#print axioms actualPhysicalFailureProbability_strict
end
end ChapterSixVolume
end

-- SevenCentralTransformInverse.lean
section
open Polynomial
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

theorem sevenCentralEvenOmegaSum (r rho:ℝ) (E O:Polynomial ℝ) (i:ℕ):
    (∑ j∈Finset.Icc (3:ℕ) 20,
      sevenCentralSlotShift r (2*i) (2*j)*sevenCentralOmegaRow r rho E O (2*j))=
      ∑ j∈Finset.Icc (3:ℕ) 20,((taylor (-r) E).coeff j+
        (if j=20 then 462*r*rho else 0))*(Nat.choose j i:ℝ)*r^(j-i):=by
  apply Finset.sum_congr rfl
  intro j _
  rw [sevenCentralSlotShift_even_even]
  have hm:(2*j)%2=0:=by omega
  have hd:(2*j)/2=j:=by omega
  have h40:2*j=40↔j=20:=by omega
  rw [sevenCentralOmegaRow,ite_eq_left hm,hd]
  simp only [h40]
  ring

theorem sevenCentralOddOmegaSum (r rho:ℝ) (E O:Polynomial ℝ) (i:ℕ):
    (∑ j∈Finset.Icc (1:ℕ) 18,
      sevenCentralSlotShift r (2*i+1) (2*j+1)*sevenCentralOmegaRow r rho E O (2*j+1))=
      ∑ j∈Finset.Icc (1:ℕ) 18,(taylor (-r) O).coeff j*(Nat.choose j i:ℝ)*r^(j-i):=by
  apply Finset.sum_congr rfl
  intro j _
  rw [sevenCentralSlotShift_odd_odd]
  have hm:¬(2*j+1)%2=0:=by omega
  have hd:(2*j+1)/2=j:=by omega
  rw [sevenCentralOmegaRow,ite_eq_right hm,hd]
  ring

theorem sevenCentralF_even_label (r rho xi:ℝ) (E O:Polynomial ℝ) (i:ℕ)
    (hdeg:E.natDegree ≤ 20) (hlo:3 ≤ i) (hhi:i ≤ 20):
    sevenCentralRhoColumn r (2*i)*rho+sevenCentralXiColumn r (2*i)*xi+
      ((∑ j∈Finset.Icc (3:ℕ) 20,
        sevenCentralSlotShift r (2*i) (2*j)*sevenCentralOmegaRow r rho E O (2*j))+
      ∑ j∈Finset.Icc (1:ℕ) 18,
        sevenCentralSlotShift r (2*i) (2*j+1)*sevenCentralOmegaRow r rho E O (2*j+1))=
      sevenCentralThetaRow E O (2*i):=by
  rw [sevenCentralEvenOmegaSum]
  simp only [sevenCentralSlotShift_even_odd,zero_mul,Finset.sum_const_zero,add_zero]
  have hm:(2*i)%2=0:=by omega
  have hd:(2*i)/2=i:=by omega
  simpa [sevenCentralRhoColumn,sevenCentralXiColumn,sevenCentralThetaRow,hm,hd] using
    sevenCentralEvenInverseRow E r rho i hdeg hlo hhi

theorem sevenCentralF_odd_label (r rho xi:ℝ) (E O:Polynomial ℝ) (i:ℕ)
    (hdeg:O.natDegree ≤ 19) (hlo:1 ≤ i) (hxi:O.coeff 19=xi):
    sevenCentralRhoColumn r (2*i+1)*rho+sevenCentralXiColumn r (2*i+1)*xi+
      ((∑ j∈Finset.Icc (3:ℕ) 20,
        sevenCentralSlotShift r (2*i+1) (2*j)*sevenCentralOmegaRow r rho E O (2*j))+
      ∑ j∈Finset.Icc (1:ℕ) 18,
        sevenCentralSlotShift r (2*i+1) (2*j+1)*sevenCentralOmegaRow r rho E O (2*j+1))=
      sevenCentralThetaRow E O (2*i+1):=by
  rw [sevenCentralOddOmegaSum]
  simp only [sevenCentralSlotShift_odd_even,zero_mul,Finset.sum_const_zero,zero_add]
  have hm:(2*i+1)%2=1:=by omega
  have hd:(2*i+1)/2=i:=by omega
  simpa [sevenCentralRhoColumn,sevenCentralXiColumn,sevenCentralThetaRow,hm,hd] using
    sevenCentralOddInverseRow O r xi i hdeg hlo hxi

/-- Actual source F_r undoes the two translated lower coefficient blocks
with separate rho and xi inputs, simultaneously for all 38 rows. -/
theorem sevenCentralF_inverse (r rho xi:ℝ) (E O:Polynomial ℝ)
    (he:E.natDegree ≤ 20) (ho:O.natDegree ≤ 19) (hxi:O.coeff 19=xi):
    (sevenCentralF r).mulVec (sevenCentralOmegaVec r rho xi E O)=
      sevenCentralThetaVec rho xi E O:=by
  funext k
  refine @Fin.addCases 2 36 (fun k=>(sevenCentralF r).mulVec
      (sevenCentralOmegaVec r rho xi E O) k=sevenCentralThetaVec rho xi E O k) ?_ ?_ k
  · exact sevenCentralF_top r rho xi E O
  · intro j
    rw [sevenCentralF_low]
    simp only [sevenCentralThetaVec,Fin.addCases_right]
    rw [sevenGraphActiveIndex_sum (fun l=>sevenCentralSlotShift r (sevenGraphActiveIndex j) l*
        sevenCentralOmegaRow r rho E O l)]
    let i:=sevenGraphActiveIndex j/2
    rcases sevenGraphActiveIndex_cases j with h|h
    · have hj:sevenGraphActiveIndex j=2*i:=by dsimp [i];omega
      rw [hj]
      exact sevenCentralF_even_label r rho xi E O i he h.2.1 h.2.2
    · have hj:sevenGraphActiveIndex j=2*i+1:=by dsimp [i];omega
      rw [hj]
      exact sevenCentralF_odd_label r rho xi E O i ho h.2.1 hxi

#print axioms sevenCentralF_inverse
end
end ChapterSixVolume
end
