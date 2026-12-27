import SevenChangeVariables
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open MeasureTheory Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2500000

/-- The actual unavoidable residual high-coordinate region after the
two original larger-cone sufficient tests. c is the exact linear shift
coefficient 10*Y42/11 in the physical Y39 row. -/
def sevenTKBad (R c:ℝ) : Set (Fin 2→ℝ) :=
  {y | y 0≠0 ∧ 2 * |y 0| < R^3 ∧
    |y 1-c*y 0| < (1/10:ℝ)*Real.sqrt (|y 0| * R^7)}

def sevenTKOuterDomain : Set (Fin 2→ℝ) :=
  {x | 0<x 0 ∧ x 0<707107/1000000 ∧ 0≤x 1 ∧ x 1<1/10}

theorem sevenTKOuterDomain_measurable : MeasurableSet sevenTKOuterDomain := by
  change MeasurableSet ({x:Fin 2→ℝ | 0<x 0} ∩
    ({x:Fin 2→ℝ | x 0<707107/1000000} ∩
     ({x:Fin 2→ℝ | 0≤x 1} ∩ {x:Fin 2→ℝ | x 1<1/10})))
  apply MeasurableSet.inter
  · apply measurableSet_lt <;> fun_prop
  · apply MeasurableSet.inter
    · apply measurableSet_lt <;> fun_prop
    · apply MeasurableSet.inter
      · apply measurableSet_le <;> fun_prop
      · apply measurableSet_lt <;> fun_prop

private theorem signedAbs (x:ℝ) :
    ∃ s:ℝ, s∈({-1,1}:Set ℝ) ∧ s * |x| = x := by
  by_cases hx:0≤x
  · refine ⟨1,by simp,?_⟩
    rw [abs_of_nonneg hx,one_mul]
  · refine ⟨-1,by simp,?_⟩
    rw [abs_of_neg (lt_of_not_ge hx)]
    ring

/-- Every genuine residual physical (gamma,Y39) lies in one of the four
actual signed t/k charts on the enlarged integration rectangle. No
assumption that the full rectangle stays in the physical square. -/
theorem sevenTKBad_covered (R c:ℝ) (hR:0<R) :
    sevenTKBad R c ⊆ ⋃ σ∈({-1,1}:Set ℝ),⋃ τ∈({-1,1}:Set ℝ),
      sevenTKChart R c σ τ '' sevenTKOuterDomain := by
  rintro y ⟨hy0,hy1,hy2⟩
  let t:=Real.sqrt (|y 0| / R^3)
  have hden:0<R^3:=pow_pos hR _
  have ht:0<t:=Real.sqrt_pos.2 (div_pos (abs_pos.mpr hy0) hden)
  have htsq:t^2=|y 0| / R^3:=Real.sq_sqrt (div_nonneg (abs_nonneg _) hden.le)
  have htab:t^2<1/2:=by
    rw [htsq]
    apply (div_lt_iff₀ hden).mpr
    linarith only [hy1]
  have htmax:t<707107/1000000:=by
    by_contra h
    have hh:(707107/1000000:ℝ)^2≤t^2 :=
      pow_le_pow_left₀ (by norm_num) (le_of_not_gt h) 2
    nlinarith only [hh,htab]
  have hsq:(R^5*t)^2=|y 0| * R^7:=by
    rw [mul_pow,htsq]
    field_simp [hR.ne']
  have hroot:Real.sqrt (|y 0| * R^7)=R^5*t:=by
    rw [←hsq,Real.sqrt_sq_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg hR.le _) ht.le)]
  let κ:=|y 1-c*y 0| / (R^5*t)
  have hk0:0≤κ:=div_nonneg (abs_nonneg _) (mul_nonneg (pow_nonneg hR.le _) ht.le)
  have hkt:κ<1/10:=by
    unfold κ
    apply (div_lt_iff₀ (mul_pos (pow_pos hR _) ht)).mpr
    rw [hroot] at hy2
    exact hy2
  obtain ⟨σ,hσ,hs⟩:=signedAbs (y 0)
  obtain ⟨τ,hτ,hu⟩:=signedAbs (y 1-c*y 0)
  apply mem_iUnion.mpr
  refine ⟨σ,mem_iUnion.mpr ⟨hσ,mem_iUnion.mpr ⟨τ,mem_iUnion.mpr ⟨hτ,?_⟩⟩⟩⟩
  let x:Fin 2→ℝ:=![t,κ]
  have hx:x∈sevenTKOuterDomain:=by
    change 0<t ∧ t<707107/1000000 ∧ 0≤κ ∧ κ<1/10
    exact ⟨ht,htmax,hk0,hkt⟩
  refine ⟨x,hx,?_⟩
  have hγ:σ*R^3*t^2=y 0:=by
    rw [htsq]
    calc
      _ = σ * |y 0| := by field_simp [hR.ne']
      _ = _ := hs
  have hΔ:τ*R^5*t*κ=y 1-c*y 0 := by
    unfold κ
    calc
      _ = τ * |y 1-c*y 0| := by field_simp [hR.ne',ht.ne']
      _ = _ := hu
  funext i
  fin_cases i
  · change σ*R^3*t^2=y 0
    exact hγ
  · change c*σ*R^3*t^2+τ*R^5*t*κ=y 1
    rw [show c*σ*R^3*t^2=c*(σ*R^3*t^2) by ring,hγ,hΔ]
    ring

#print axioms sevenTKOuterDomain_measurable
#print axioms sevenTKBad_covered
end
end ChapterSixVolume
