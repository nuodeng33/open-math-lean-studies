module

public import MAISO2Jet

@[expose] public section

/-! Two-contact interpolation without matrix norms. One positive
contact uses a pair of odd bump functions; reflection supplies the
negative contact whenever the original function is odd. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology
namespace MAIS.O2.Scalar
noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse

variable {x y t a c δ B : ℝ}


variable {f g h : ℝ → ℝ} {ε : ℝ}

theorem quadratic_close (hf : SmoothTest f) (v : Batch) (F : ℝ → ℝ)
    (hx : |x| ≤ 1) (he : 0 < ε) (hv : runMean v F x = f x)
    (hs : runSlope v F x = deriv f x)
    (hc : ∀ z, |z| ≤ 1 → |runCurv v F z - deriv (deriv f) z| ≤ ε)
    (z : ℝ) (hz : |z| ≤ 1) : |runMean v F z - f z| ≤ ε*(z-x)^2 := by
  let E := fun z => runMean v F z - f z
  let D := fun z => runSlope v F z - deriv f z
  let C := fun z => runCurv v F z - deriv (deriv f) z
  have hd (w : ℝ) : HasDerivAt E (D w) w :=
    (run_deriv v F w).sub (hf.first w).hasDerivAt
  have hdd (w : ℝ) : HasDerivAt D (C w) w :=
    (slope_deriv v F w).sub (hf.second w).hasDerivAt
  have hx' : x ∈ Icc (-1:ℝ) 1 := abs_le.mp hx
  have hz' : z ∈ Icc (-1:ℝ) 1 := abs_le.mp hz
  have hD : ∀ w ∈ uIcc x z, ‖D w‖ ≤ ε * |z-x| := by
    intro w hw
    have h1 := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f:=D) (f':=C) (fun t _ => (hdd t).hasDerivWithinAt)
      (C:=ε) (fun t ht => by rw [Real.norm_eq_abs];exact hc t (abs_le.mpr ht)) hx'
      (uIcc_subset_Icc hx' hz' hw)
    rw [show D x = 0 by unfold D;rw [hs,sub_self],sub_zero,Real.norm_eq_abs (w-x)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hw) he.le)
  have h1 := (convex_Icc (min x z) (max x z)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=E) (f':=D) (fun t _ => (hd t).hasDerivWithinAt)
    hD (left_mem_uIcc) (right_mem_uIcc)
  rw [show E x = 0 by unfold E;rw [hv,sub_self],sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_assoc,←sq,sq_abs] at h1
  exact h1

#print axioms quadratic_close

theorem fit (hf : SmoothTest f) (hg : SmoothTest g) (hh : SmoothTest h)
    (hx : |x| ≤ 1)
    (hd : g x * deriv h x - h x * deriv g x ≠ 0) :
    ∃ A C : Batch → ℝ, Tendsto A bulk (𝓝 0) ∧ Tendsto C bulk (𝓝 0) ∧
      ∀ᶠ v in bulk, runMean v (corrected f g h A C v) x = f x ∧
                    runSlope v (corrected f g h A C v) x = deriv f x := by
  let P := fun v => f x - runMean v f x
  let Q := fun v => deriv f x - runSlope v f x
  let d := fun v => runMean v g x * runSlope v h x - runMean v h x * runSlope v g x
  let A := fun v => (P v * runSlope v h x - runMean v h x * Q v)/d v
  let C := fun v => (runMean v g x * Q v - P v * runSlope v g x)/d v
  have hP : Tendsto P bulk (𝓝 0) := by
    simpa [P] using (hf.values.atPoint hx).const_sub (f x)
  have hQ : Tendsto Q bulk (𝓝 0) := by
    simpa [Q] using (hf.slants.atPoint hx).const_sub (deriv f x)
  have hG := hg.values.atPoint hx
  have hH := hh.values.atPoint hx
  have hG' := hg.slants.atPoint hx
  have hH' := hh.slants.atPoint hx
  have hD : Tendsto d bulk (𝓝 (g x * deriv h x - h x * deriv g x)) :=
    (hG.mul hH').sub (hH.mul hG')
  refine ⟨A,C,?_,?_,?_⟩
  · have hlim := ((hP.mul hH').sub (hH.mul hQ)).div hD hd
    simp only [zero_mul,mul_zero,sub_zero,zero_div] at hlim
    convert hlim using 1
  · have hlim := ((hG.mul hQ).sub (hP.mul hG')).div hD hd
    simp only [zero_mul,mul_zero,sub_zero,zero_div] at hlim
    convert hlim using 1
  filter_upwards [hD.eventually_ne hd] with v hv
  rw [correct_mean,correct_slope]
  unfold A C P Q
  constructor <;> field_simp <;> unfold d <;> ring

#print axioms fit

end
end MAIS.O2.Scalar
