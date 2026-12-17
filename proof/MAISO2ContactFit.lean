module

public import MAISO2Hermite

@[expose] public section

/-! Finite estimator with uniform quadratic error at a prescribed
contact. Odd targets give simultaneous interpolation at ±x. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology
namespace MAIS.O2.Scalar
noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse

variable {x y t a c δ B : ℝ}


variable {f g h : ℝ → ℝ} {ε M : ℝ}

def collar : ContDiffBump (0:ℝ) := ⟨2,3,by norm_num,by norm_num⟩

def trimmed (f : ℝ → ℝ) := (collar : ℝ → ℝ)*f

theorem trimmed_ok (hf : ContDiff ℝ 2 f) : SmoothTest (trimmed f) :=
  ⟨collar.contDiff.mul hf,collar.hasCompactSupport.mul_right⟩

theorem trimmed_eq (f : ℝ → ℝ) (hx : |x| ≤ 1) : trimmed f =ᶠ[𝓝 x] f := by
  have h1 : x ∈ Metric.ball (0:ℝ) collar.rIn := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact hx.trans_lt (by norm_num [collar])
  filter_upwards [collar.eventuallyEq_one_of_mem_ball h1] with y hy
  change collar y = 1 at hy
  simp [trimmed,hy]

theorem trimmed_odd (hf : ∀ z, f (-z) = -f z) (z : ℝ) :
    trimmed f (-z) = - trimmed f z := by
  simp only [trimmed,Pi.mul_apply,collar.neg,hf,mul_neg]

theorem reflected_mean (v : Batch) (hf : ∀ z, f (-z) = -f z) (z : ℝ) :
    runMean v f (-z) = -runMean v f z := by
  unfold runMean
  rw [show coinAt v.b z = 1-coinAt v.b (-z) by unfold coinAt;ring]
  apply avg_mirror
  intro k hk
  have h1 : v.loc k = -v.loc (v.size-k) := by
    unfold Batch.loc
    rw [Nat.cast_sub hk]
    ring
  rw [samples,samples,h1,hf]

theorem contact_fit (hf : ContDiff ℝ 2 f) (hm : ∀ z, |f z| ≤ M)
    (hx : |x| ≤ 1) (hp : 0 < x) (he : 0 < ε) :
    ∀ᶠ v in bulk, ∃ F : ℝ → ℝ, (∀ z, |F z| ≤ M+ε) ∧
      (∀ z, |z| ≤ 1 → |runMean v F z - f z| ≤ ε*(z-x)^2) ∧
      ((∀ z, f (-z) = -f z) → ∀ z, runMean v F (-z) = -runMean v F z) := by
  let g := fun z : ℝ => z
  let h := fun z : ℝ => z^3
  have hg : ContDiff ℝ 2 g := contDiff_id
  have hh : ContDiff ℝ 2 h := by unfold h;fun_prop
  have hd : trimmed g x * deriv (trimmed h) x - trimmed h x * deriv (trimmed g) x ≠ 0 := by
    rw [(trimmed_eq g hx).eq_of_nhds,(trimmed_eq h hx).eq_of_nhds,
      (trimmed_eq g hx).deriv_eq,(trimmed_eq h hx).deriv_eq,
      show deriv g x = 1 from (hasDerivAt_id' x).deriv,
      show deriv h x = 3*x^2 by simpa [h] using ((hasDerivAt_id' x).pow 3).deriv]
    change x*(3*x^2)-x^3*1 ≠ 0
    linarith only [pow_pos hp 3]
  obtain ⟨A,C,hA,hC,he'⟩ := fit (trimmed_ok hf) (trimmed_ok hg) (trimmed_ok hh) hx hd
  filter_upwards [he',(trimmed_ok hg).shrink hA (half_pos he),(trimmed_ok hh).shrink hC (half_pos he),
    corrected_approx (trimmed_ok hf) (trimmed_ok hg) (trimmed_ok hh) hA hC ε he]
      with v hv h1 h2 h3
  let F := corrected (trimmed f) (trimmed g) (trimmed h) A C v
  refine ⟨F,?_,?_,?_⟩
  · intro z
    have h4 : |trimmed f z| ≤ M := by
      rw [trimmed,Pi.mul_apply,abs_mul,abs_of_nonneg collar.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) collar.le_one).trans (hm z)
    unfold F corrected
    apply le_trans (abs_add_le _ _)
    linarith only [h4,h1 z,h2 z,abs_add_le (trimmed f z) (A v * trimmed g z)]
  · intro z hz
    rw [←(trimmed_eq f hz).eq_of_nhds]
    exact quadratic_close (trimmed_ok hf) v F hx he hv.1 hv.2 h3 z hz
  · intro ho
    apply reflected_mean
    intro z
    unfold F corrected
    rw [trimmed_odd ho, trimmed_odd (f:=g) (fun _ => rfl),
      trimmed_odd (f:=h) (by intro y;unfold h;ring)]
    ring

#print axioms contact_fit

end
end MAIS.O2.Scalar
