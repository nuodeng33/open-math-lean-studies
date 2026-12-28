module
public import SignCompetition.ArtificialCurvesBranches
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Topology SignBudget StructureCompetition
namespace SignCompetition.Zero
local instance : NeZero (Pencil.width 0) := ⟨by decide⟩

private lemma pair_eta (z:Params 0) : pair (z 0) (z 1)=z := by
  funext i
  change Fin 2 at i
  fin_cases i <;> rfl

/-- Both intervals remove the intercept in the slope bounds, exactly in the
original program and its full continuous uniform target. -/
lemma actual_slope_bounds {z:Params 0} {δ ε x:ℝ}
    (hf:Fits (program 0 z) δ ε) (hx:x∈Icc δ 1) : 1-ε≤z 1*x ∧ z 1*x≤1+ε := by
  have he : z=pair (z 0) (z 1) := (pair_eta z).symm
  obtain ⟨h,g⟩:=hf.2 x hx
  rw [he,pair_eval,abs_le] at h g
  exact ⟨by linarith,by linarith⟩

lemma value_branch_lower (c:Branch artificial) (δ:ℝ) :
    E 0 δ≤value (branchWeights artificial c) δ := by
  apply (Metric.le_infDist ((branch_nonempty artificial c).image _)).mpr
  rintro _ ⟨z,_,rfl⟩
  exact E_le (program_feasible 0 z) (dist_le_iff.mp le_rfl)

lemma plateau_fits_left {δ:ℝ} (hd:0<δ) (h:δ≤1/2) :
    Fits (program 0 (pair 0 (4/3))) δ (1-4*δ/3) := by
  refine ⟨by linarith,?_⟩
  rintro x ⟨hx,hx'⟩
  simp only [pair_eval,zero_add,abs_le]
  constructor <;> constructor <;> linarith

lemma plateau_fits_right {δ:ℝ} (h:1/2≤δ) (_hd:δ<1) :
    Fits (program 0 (pair 0 (4/3))) δ (1/3) := by
  refine ⟨by norm_num,?_⟩
  rintro x ⟨hx,hx'⟩
  simp only [pair_eval,zero_add,abs_le]
  constructor <;> constructor <;> linarith

private lemma left_boundary (c:Branch artificial)
    (hc:componentSet (finiteOutput 0 0 ∘ artificial) c=artificialLeft) :
    ((0,-1):ℝ×ℝ)∈closure (componentSet (finiteOutput 0 0 ∘ artificial) c) := by
  rw [hc]
  unfold artificialLeft
  rw [closure_prod_eq,closure_univ,closure_Iio]
  exact ⟨mem_univ _,le_rfl⟩
private lemma right_boundary (c:Branch artificial)
    (hc:componentSet (finiteOutput 0 0 ∘ artificial) c=artificialRight) :
    ((0,1):ℝ×ℝ)∈closure (componentSet (finiteOutput 0 0 ∘ artificial) c) := by
  rw [hc]
  unfold artificialRight
  rw [closure_prod_eq,closure_univ,closure_Ioi]
  exact ⟨mem_univ _,le_rfl⟩

private lemma artificial_boundary_upper {c:Branch artificial} {δ ε:ℝ}
    (hd:0≤δ) (p:ℝ×ℝ)
    (hp:p∈closure (componentSet (finiteOutput 0 0 ∘ artificial) c))
    (he:artificial p=pair 0 (4/3)) (hf:Fits (program 0 (pair 0 (4/3))) δ ε) :
    value (branchWeights artificial c) δ≤ε := by
  refine (value_of_approximation hd (z:=artificial p) ?_).trans (dist_le_iff.mpr (he.symm ▸ hf))
  rw [branchWeights,←image_comp]
  exact mem_closure_image ((continuous_output 0 0).comp continuous_artificial).continuousAt hp

/-- Whole left-component curve on the clamped half of the gap interval. -/
theorem artificial_left_clamp {c:Branch artificial}
    (hc:componentSet (finiteOutput 0 0 ∘ artificial) c=artificialLeft)
    {δ:ℝ} (hd:0<δ) (h:δ≤1/2) :
    value (branchWeights artificial c) δ=1-4*δ/3 := by
  apply le_antisymm
  · apply artificial_boundary_upper hd.le (0,-1) (left_boundary c hc) _ (plateau_fits_left hd h)
    change pair 0 (4/3+deadzoneMap (-1))=pair 0 (4/3)
    rw [deadzoneMap_of_le (by norm_num)]
    norm_num
  · apply (Metric.le_infDist ((branch_nonempty artificial c).image _)).mpr
    rintro _ ⟨z,hz,rfl⟩
    have hs := branch_left_slope hc hz
    have hf : Fits (program 0 z) δ (dist (goal δ) (output 0 δ z)) := dist_le_iff.mp le_rfl
    have hl := (actual_slope_bounds hf (show δ∈Icc δ 1 from ⟨le_rfl,by linarith⟩)).1
    have hm := mul_le_mul_of_nonneg_right hs.le hd.le
    linarith

/-- Whole right-component curve on the clamped half of the gap interval. -/
theorem artificial_right_clamp {c:Branch artificial}
    (hc:componentSet (finiteOutput 0 0 ∘ artificial) c=artificialRight)
    {δ:ℝ} (h:1/2≤δ) (hd:δ<1) :
    value (branchWeights artificial c) δ=1/3 := by
  apply le_antisymm
  · apply artificial_boundary_upper (by linarith) (0,1) (right_boundary c hc) _ (plateau_fits_right h hd)
    change pair 0 (4/3+deadzoneMap 1)=pair 0 (4/3)
    rw [deadzoneMap_of_ge (by norm_num)]
    norm_num
  · apply (Metric.le_infDist ((branch_nonempty artificial c).image _)).mpr
    rintro _ ⟨z,hz,rfl⟩
    have hs := branch_right_slope hc hz
    have hf : Fits (program 0 z) δ (dist (goal δ) (output 0 δ z)) := dist_le_iff.mp le_rfl
    have hl := (actual_slope_bounds hf (show (1:ℝ)∈Icc δ 1 from ⟨hd.le,le_rfl⟩)).2
    rw [mul_one] at hl
    linarith

theorem artificial_left_opt {c:Branch artificial}
    (hc:componentSet (finiteOutput 0 0 ∘ artificial) c=artificialLeft)
    {δ:ℝ} (h:1/2<δ) (hd:δ<1) :
    value (branchWeights artificial c) δ=E 0 δ := by
  have hδ:δ∈Ioo (0:ℝ) 1 := ⟨by linarith,hd⟩
  have ha : 2/(1+δ)<(4/3:ℝ) := (div_lt_iff₀ (by linarith)).2 (by linarith)
  exact le_antisymm (value_le (branch_left_pair hc 0 _ ha) (continuous_optimal.2 δ hδ))
    (value_branch_lower c δ)

theorem artificial_right_opt {c:Branch artificial}
    (hc:componentSet (finiteOutput 0 0 ∘ artificial) c=artificialRight)
    {δ:ℝ} (hd:0<δ) (h:δ<1/2) :
    value (branchWeights artificial c) δ=E 0 δ := by
  have hδ:δ∈Ioo (0:ℝ) 1 := ⟨hd,by linarith⟩
  have ha : (4/3:ℝ)<2/(1+δ) := (lt_div_iff₀ (by linarith)).2 (by linarith)
  exact le_antisymm (value_le (branch_right_pair hc 0 _ ha) (continuous_optimal.2 δ hδ))
    (value_branch_lower c δ)

def leftCurve (δ:ℝ) : ℝ := if δ≤1/2 then 1-4*δ/3 else (1-δ)/(1+δ)
def rightCurve (δ:ℝ) : ℝ := if δ<1/2 then (1-δ)/(1+δ) else 1/3

/-- The exact two error curves on the whole original interval of positive gaps,
including the nonattained crossing. -/
theorem artificial_full_curves {l r:Branch artificial}
    (hL:componentSet (finiteOutput 0 0 ∘ artificial) l=artificialLeft)
    (hR:componentSet (finiteOutput 0 0 ∘ artificial) r=artificialRight) :
    ∀ δ∈Ioo (0:ℝ) 1,
      value (branchWeights artificial l) δ=leftCurve δ ∧
      value (branchWeights artificial r) δ=rightCurve δ := by
  intro δ hδ
  constructor
  · unfold leftCurve
    split_ifs with h
    · exact artificial_left_clamp hL hδ.1 h
    · rw [artificial_left_opt hL (lt_of_not_ge h) hδ.2,error hδ.1 hδ.2]
  · unfold rightCurve
    split_ifs with h
    · rw [artificial_right_opt hR hδ.1 h,error hδ.1 hδ.2]
    · exact artificial_right_clamp hR (le_of_not_gt h) hδ.2

theorem artificial_crossing_nonattained {c:Branch artificial}
    (hc:componentSet (finiteOutput 0 0 ∘ artificial) c=artificialLeft ∨
      componentSet (finiteOutput 0 0 ∘ artificial) c=artificialRight) :
    value (branchWeights artificial c) (1/2)=1/3 ∧
      ¬∃ z∈branchWeights artificial c,Fits (program 0 z) (1/2) (1/3) := by
  constructor
  · rcases hc with h|h
    · rw [artificial_left_clamp h (by norm_num) (le_refl (1/2:ℝ))]
      norm_num
    · exact artificial_right_clamp h le_rfl (by norm_num)
  · rintro ⟨z,hz,hf⟩
    have h1 := (actual_slope_bounds hf (show (1/2:ℝ)∈Icc (1/2:ℝ) 1 by norm_num)).1
    have h2 := (actual_slope_bounds hf (show (1:ℝ)∈Icc (1/2:ℝ) 1 by norm_num)).2
    rcases hc with h|h
    · have hs := branch_left_slope h hz
      linarith
    · have hs := branch_right_slope h hz
      linarith

#print axioms artificial_full_curves
#print axioms artificial_crossing_nonattained
end SignCompetition.Zero
