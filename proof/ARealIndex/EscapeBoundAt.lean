module

public import ARealIndex.LocalCrossingAt
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace MultiplicationBudget.ARealIndex
open Set Filter Topology
noncomputable section

-- Derivatives bounded on a genuine small real product box imply a uniform
-- estimate for the radial equation, without excluding either sign of z.
theorem radial_escape_bound_at (f : ℝ → ℝ → ℝ) (A : ℝ → ℝ)
    (hf : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2) (0,0))
    (hA : ContinuousAt A 0) (hA0 : A 0 ≠ 0)
    (hboundary : ∀ᶠ x in 𝓝 (0:ℝ), f x 0 = x^3*A x) :
    ∃ a B : ℝ, 0 < a ∧ 0 < B ∧
      ∀ t y : ℝ, t ≠ 0 → |t*y| < a → |t^3| < a →
        radial f (t*y) (t^3) = 0 → |y| ≤ B := by
  let M := |dz f 0 0|+1
  have hM : 0 < M := by dsimp [M]; linarith [abs_nonneg (dz f 0 0)]
  have hmU : |dz f 0 0|<M := by dsimp [M]; linarith
  have hU : ∀ᶠ p in 𝓝 ((0,0):ℝ × ℝ), |dz f p.1 p.2|<M :=
    ContinuousAt.eventually_lt (continuous_dz_at f _ hf).abs continuousAt_const hmU
  have hdiff0 := hf.eventually (by norm_num)
  obtain ⟨r,hr,hrU⟩ := Metric.eventually_nhds_iff.mp (hU.and hdiff0)
  have hc : 0 < |A 0| := abs_pos.mpr hA0
  have hmV : |A 0|/2 < |A 0| := by linarith
  have hV : ∀ᶠ x in 𝓝 (0:ℝ), |A 0|/2 < |A x| :=
    ContinuousAt.eventually_lt continuousAt_const hA.abs hmV
  obtain ⟨s,hs,hsV⟩ := Metric.eventually_nhds_iff.mp (hV.and hboundary)
  let a := min r s/2
  have ha : 0 < a := div_pos (lt_min hr hs) (by norm_num)
  have har : a < r := by dsimp [a]; linarith [min_le_left r s]
  have has : a < s := by dsimp [a]; linarith [min_le_right r s]
  let B := max 1 (5*M/(2* |A 0|))
  have hB : 1 ≤ B := le_max_left _ _
  have hB' : 0 < B := by linarith
  refine ⟨a,B,ha,hB',?_⟩
  intro t y ht hx hz hzero
  let x := t*y
  let z := t^3
  have hx' : |x| < a := hx
  have hz' : |z| < a := hz
  have hdz (w : ℝ) (hw : w ∈ Icc (-a) a) : |dz f x w| ≤ M := by
    have H := hrU (y:=(x,w)) (by
      rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero]
      exact ⟨lt_trans hx' har,lt_of_le_of_lt (abs_le.mpr hw) har⟩)
    exact le_of_lt H.1
  have hAt := hsV (y:=x) (by simpa [Real.dist_eq] using lt_trans hx' has)
  have hboundA : |A 0|/2 ≤ |A x| := le_of_lt hAt.1
  have hdiff (w : ℝ) (hw : w ∈ Icc (-a) a) : DifferentiableAt ℝ (f x) w := by
    have H := hrU (y:=(x,w)) (by
      rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero]
      exact ⟨lt_trans hx' har,lt_of_le_of_lt (abs_le.mpr hw) har⟩)
    have hp : DifferentiableAt ℝ (fun w : ℝ => (x,w)) w := by fun_prop
    exact (H.2.differentiableAt (by norm_num)).comp w hp
  have hLip : |f x z - f x 0| ≤ M* |z| := by
    have H := (convex_Icc (-a) a).norm_image_sub_le_of_norm_deriv_le hdiff
      (fun w hw => by simpa [Real.norm_eq_abs,dz] using hdz w hw)
      (show 0 ∈ Icc (-a) a by constructor <;> linarith)
      (show z ∈ Icc (-a) a from abs_le.mp hz'.le)
    simpa [Real.norm_eq_abs] using H
  have hzero' : 4*f x z-z*dz f x z = 0 := hzero
  have heq : 4*f x 0 = z*dz f x z-4*(f x z-f x 0) := by linarith
  have hupper : 4* |f x 0| ≤ 5*M* |z| := by
    calc
      4* |f x 0| = |4*f x 0| := by rw [abs_mul]; norm_num
      _ = |z*dz f x z-4*(f x z-f x 0)| := by rw [heq]
      _ ≤ |z*dz f x z|+|4*(f x z-f x 0)| := abs_sub _ _
      _ = |z| * |dz f x z|+4* |f x z-f x 0| := by rw [abs_mul,abs_mul]; norm_num
      _ ≤ |z| *M+4*(M* |z|) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (hdz z (abs_le.mp hz'.le)) (abs_nonneg z))
          (mul_le_mul_of_nonneg_left hLip (by norm_num))
      _ = _ := by ring
  have hlower : 2* |A 0| * |x|^3 ≤ 4* |f x 0| := by
    rw [hAt.2,show |x^3*A x| = |x|^3* |A x| by rw [abs_mul,abs_pow]]
    calc
      2* |A 0| * |x|^3 = 4* |x|^3*(|A 0|/2) := by ring
      _ ≤ 4* |x|^3* |A x| := mul_le_mul_of_nonneg_left hboundA (by positivity)
      _ = _ := by ring
  have H := le_trans hlower hupper
  dsimp [x,z] at H
  rw [abs_mul,abs_pow, mul_pow] at H
  have H' : (2* |A 0| * |y|^3)* |t|^3 ≤ (5*M)* |t|^3 := by
    convert H using 1; ring
  have H'' : 2* |A 0| * |y|^3 ≤ 5*M :=
    le_of_mul_le_mul_right H' (pow_pos (abs_pos.mpr ht) 3)
  have H''' : |y|^3 ≤ 5*M/(2* |A 0|) := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  have hBcube : B ≤ B^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hB) (sq_nonneg B)]
  have hycube : |y|^3 ≤ B^3 := H'''.trans ((le_max_right _ _).trans hBcube)
  exact le_of_not_gt fun hy => not_lt_of_ge hycube ((show Odd (3:ℕ) by decide).pow_lt_pow.mpr hy)

end
end MultiplicationBudget.ARealIndex
