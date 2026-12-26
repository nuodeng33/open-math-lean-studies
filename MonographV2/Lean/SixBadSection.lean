import SixLayercake
open Set MeasureTheory
open scoped ENNReal
namespace ChapterSixVolume
noncomputable section

def actualDelta (gamma c h : ℝ) : ℝ := h-(7/8)*c*gamma
def actualLambda (gamma c h k : ℝ) : ℝ := k-(13/16)*c*actualDelta gamma c h-(91/256)*c^2*gamma

def sixBadPair (gamma : ℝ) (z : SixData) : Set (ℝ × ℝ) :=
  {v | 0 < |gamma| ∧ 50*|gamma| < 1 ∧
    (50*|gamma|)^(2/3:ℝ)<sixRadius (50*|gamma|) z ∧
    |actualDelta gamma (z.1 0) v.1| ≤ (19/3)*|gamma| *sixRadius (50*|gamma|) z/(68/5) ∧
    |actualLambda gamma (z.1 0) v.1 v.2| ≤ 57^2*|gamma| *(sixRadius (50*|gamma|) z/(68/5))^2}

/-- The actual three-row miss condition is bounded by the original triangular
coefficient sections, with the allowance for strict to weak inequality. -/
theorem sixBadPair_bound (gamma : ℝ) (z : SixData) :
    (unitLaw.prod unitLaw) (sixBadPair gamma z) ≤
      if 0 < |gamma| ∧ 50*|gamma| < 1 ∧
          (50*|gamma|)^(2/3:ℝ)<sixRadius (50*|gamma|) z then
        ENNReal.ofReal ((57^3/(9*(68/5)^3):ℝ)*|gamma| ^2*(sixRadius (50*|gamma|) z)^3)
      else 0 := by
  by_cases hh : 0 < |gamma| ∧ 50*|gamma| < 1 ∧
      (50*|gamma|)^(2/3:ℝ)<sixRadius (50*|gamma|) z
  · rw [ite_eq_left hh]
    let R := sixRadius (50*|gamma|) z
    let r := (19/3:ℝ)*|gamma| *R/(68/5)
    let s := 57^2*|gamma| *(R/(68/5))^2
    let c := z.1 0
    let d := -(7/8:ℝ)*c*gamma
    let e := fun h : ℝ => -(13/16:ℝ)*c*actualDelta gamma c h-(91/256)*c^2*gamma
    have hr : 0≤r := by dsimp [r]; exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (sixRadius_nonneg _ _)) (by norm_num)
    have hs : 0≤s := by dsimp [s]; positivity
    have he : Measurable e := by unfold e actualDelta; fun_prop
    have hset : sixBadPair gamma z ⊆ triangularTest d e r s := by
      intro v hv
      rcases hv with ⟨_,_,_,hD,hL⟩
      constructor
      · change |v.1+d| ≤r
        convert hD using 1
        simp only [d,actualDelta,c]
        congr 1
        ring
      · change |v.2+e v.1| ≤s
        convert hL using 1
        simp only [e,actualLambda,c]
        congr 1
        ring
    have hi := (measure_mono hset).trans (triangle_volume_upper he hr hs)
    convert hi using 2
    unfold r s
    ring
  · rw [ite_eq_right hh]
    have hs : sixBadPair gamma z = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact hh ⟨hv.1,hv.2.1,hv.2.2.1⟩
    rw [hs,measure_empty]

#print axioms sixBadPair_bound
end
end ChapterSixVolume
