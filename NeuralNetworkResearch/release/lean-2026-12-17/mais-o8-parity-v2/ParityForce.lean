import ParityAxis

/-! Smooth chamber extension of the physical update, with the readout
    factor removed by divided differences at zero. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Original
open Plane Mixed Finset Real
attribute [local irreducible] pattern
variable {s : ℝ}

def forceTerm (σ d : ℝ) (U : Hidden) (i : Site) :=
  weight eps i * decay (label i*(σ*d*g U i))*label i

def force (m : Choice) (σ d : ℝ) (U : Hidden) : Hidden :=
   (∑ i ∈ pattern m, forceTerm σ d U i,
    ∑ i ∈ pattern m, forceTerm σ d U i * (p i:ℝ),
    ∑ i ∈ pattern m, forceTerm σ d U i * (c i:ℝ))

def nonlinear (m : Choice) (σ d : ℝ) (U : Hidden) :=
    ∑ i ∈ pattern m, weight eps i * g U i ^ 2 * bend (label i*(σ*d*g U i))

def multiplier (m : Choice) (σ b d s : ℝ) (w : W) :=
  nonlinear m σ d (axis b d s w) - 1 - σ*b*baseSum m (fun i => g (T w) i)

theorem active_axis (m : Choice) (hs : 0 < s) (i : Site) :
    (if i ∈ pattern m then g (ray s) i else 0) = max (g (ray s) i) 0 := by
  rw [ray_height]
  by_cases hl : i ∈ pattern m
  · rw [if_pos hl]
    have hz : 0 ≤ H i := (pattern_iff.mp hl).elim (fun h => h.le) (fun h => h.1.ge)
    exact (max_eq_left (mul_nonneg (by positivity) (Int.cast_nonneg.mpr hz))).symm
  · rw [if_neg hl]
    have hz : H i ≤ 0 := le_of_not_gt (fun h => hl (pattern_iff.mpr (.inl h)))
    exact (max_eq_right (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (Int.cast_nonpos.mpr hz))).symm

theorem submeasure (m : Choice) (hs : 0 < s) (f : Site → ℝ) :
    ∑ i ∈ pattern m, f i * g (ray s) i =
       ∑ i : Site, f i * max (g (ray s) i) 0 := by
  simp_rw [← active_axis m hs,mul_ite,mul_zero]
  rw [←sum_filter,filter_mem_eq_inter,univ_inter]

theorem centered (m : Choice) (hs : 0 < s) : baseSum m (fun i => g (ray s) i) = 0 := by
  rw [baseSum,←sum_div,submeasure m hs (fun i => weight eps i * label i)]
  rw [show ∑ i : Site, weight eps i * label i * max (g (ray s) i) 0 = 0 from
    balanced_ray hs.le,zero_div]

theorem base_axis (m : Choice) (hs : 0 < s) (b d : ℝ) (w : W) :
    baseSum m (fun i => g (axis b d s w) i) = b*d*baseSum m (fun i => g (T w) i) := by
  calc
    _ = baseSum m (fun i => g (ray s) i)+b*d*baseSum m (fun i => g (T w) i) := by
      rw [baseSum,baseSum,baseSum,mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [axis_step]
      ring
    _ = _ := by rw [centered m hs,zero_add]

theorem original_force (m : Choice) (σ : ℝ) (U : Hidden) :
    force m σ 0 U = (baseSum m (fun _ => 1),baseSum m (fun i => p i),baseSum m (fun i => c i)) := by
  simp only [force,baseSum,forceTerm,decay,mul_zero,zero_mul,exp_zero,mul_one]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> apply sum_congr rfl <;> intro i _ <;> ring

theorem orthogonal_force (m : Choice) (σ : ℝ) (U : Hidden) :
    longitudinal (force m σ 0 U) = 0 := by
  have ho := centered m (by norm_num : (0:ℝ)<1)
  rw [original_force,longitudinal,dot]
  apply (div_eq_zero_iff).mpr
  left
  refine Eq.trans ?_ ho
  simp only [baseSum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [ray,one_smul,g,gate,x]
  ring

theorem lateral_force (m : Choice) (σ : ℝ) (U : Hidden) :
    lateral (force m σ 0 U) = drift m := by
  rw [lateral,orthogonal_force,original_force,ray,zero_smul,sub_zero]
  rfl

theorem bend_at_zero : bend 0 = 1/4 := by
  have ht : ContinuousAt bend 0 := (continuousAt_dslope_same.mpr (decay_deriv 0).differentiableAt).neg
  exact tendsto_nhds_unique ht.tendsto bend_zero

theorem multiplier_center (m : Choice) (σ : ℝ) (hs : 0 < s) (w : W) :
    multiplier m σ 0 0 s w = qRay s := by
  have hk : axis 0 0 s w = ray s := by simp [axis]
  rw [multiplier,hk,mul_zero,zero_mul,sub_zero,qRay]
  have hq : limitQ 1 (ray s) = Kval*s^2 := by rw [curvature_ray hs.le];ring
  rw [← hq,limitQ,nonlinear,mul_sum]
  simp only [mul_zero,zero_mul,bend_at_zero]
  rw [← show (univ.filter fun i : Site => i ∈ pattern m) = pattern m by
    rw [filter_mem_eq_inter,univ_inter],sum_filter]
  apply congrArg (· - 1)
  apply sum_congr rfl
  intro i _
  rw [←active_axis m hs]
  split <;> ring

end MAIS.CoinLine.Parity.Original
