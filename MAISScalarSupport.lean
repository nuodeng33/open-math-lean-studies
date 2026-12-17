module

public import MAISScalarCode

@[expose] public section

/-! Essential one-sided suprema and strict positivity of the gain from a unit atom. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology
namespace MAIS.AlignmentFrontier.Tied.Recovery
noncomputable section
variable {s α : ℝ} {m : ℕ} {σ : Bool} {w : Fin m → ℝ}

def hidden (w x : Fin m → ℝ) := ∑ i, w i*x i
def height (w : Fin m → ℝ) (σ : Bool) := ∑ i, relu (sign σ*w i)
def corner (w : Fin m → ℝ) (σ : Bool) (i : Fin m) : ℝ := if 0 < sign σ*w i then 1 else 0
def G (w : Fin m → ℝ) (s α : ℝ) (σ : Bool) :=
  ∫ x, gain α 1 (sign σ * hidden w x) ∂inputLaw m s

theorem hidden_cont (w : Fin m → ℝ) : Continuous (hidden w) := by unfold hidden; fun_prop

theorem height_upper {x : Fin m → ℝ} (hx : x ∈ Icc (0 : Fin m → ℝ) 1) :
    sign σ * hidden w x ≤ height w σ := by
  rw [hidden,Finset.mul_sum,height]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc]
  rcases le_total 0 (sign σ*w i) with h|h
  · rw [relu,max_eq_right h]
    exact mul_le_of_le_one_right h (hx.2 i)
  · rw [relu,max_eq_left h]
    exact mul_nonpos_of_nonpos_of_nonneg h (hx.1 i)

theorem exact_height (w : Fin m → ℝ) (σ : Bool) :
    sign σ * hidden w (corner w σ) = height w σ := by
  rw [hidden,Finset.mul_sum,height]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc,corner,relu]
  split
  · rename_i h
    rw [mul_one,max_eq_right h.le]
  · rename_i h
    rw [mul_zero,max_eq_left (not_lt.mp h)]

theorem height_pos : 0 < height w σ ↔ σ ∈ signs w := by
  constructor
  · contrapose!
    intro h
    change ¬∃ i, 0 < sign σ * w i at h
    push_neg at h
    simp [height,relu,fun i => max_eq_left (h i)]
  · rintro ⟨i,hi⟩
    exact (hi.trans_le (le_max_right 0 _)).trans_le
      (Finset.single_le_sum (f := fun j => relu (sign σ*w j)) (fun _ _ => le_max_left _ _)
        (Finset.mem_univ i))

private theorem prob (hs : 0 ≤ s) (hs' : s ≤ 1) : IsProbabilityMeasure (coordinateLaw s) := by
  constructor
  simp only [coordinateLaw, Measure.add_apply, Measure.smul_apply,
    smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one,
    Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  rw [← ENNReal.ofReal_add hs (sub_nonneg.mpr hs')]
  norm_num

theorem corner_ball (hs : 0 < s) (hs' : s < 1) (w : Fin m → ℝ) (σ : Bool) {r : ℝ}
    (hr : 0 < r) : 0 < inputLaw m s (Metric.ball (corner w σ) r) := by
  letI := prob hs.le hs'.le
  rw [inputLaw,Measure.pi_ball _ _ hr]
  rw [pos_iff_ne_zero,Finset.prod_ne_zero_iff]
  intro i _
  rw [← pos_iff_ne_zero]
  unfold corner
  split
  · have hsub : Ioo (max 0 (1-r)) 1 ⊆ Metric.ball (1:ℝ) r ∩ Icc (0:ℝ) 1 := by
      intro t ht
      have h₀ := (max_lt_iff.mp ht.1).1
      have h₁ := (max_lt_iff.mp ht.1).2
      exact ⟨by rw [Real.ball_eq_Ioo]; exact ⟨h₁,by linarith [ht.2]⟩,h₀.le,ht.2.le⟩
    have hm : 0 < volume (Ioo (max 0 (1-r)) (1:ℝ)) := by
      rw [Real.volume_Ioo,ENNReal.ofReal_pos]
      exact sub_pos.mpr (max_lt zero_lt_one (by linarith))
    rw [coordinateLaw,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,
      smul_eq_mul,Measure.restrict_apply measurableSet_ball]
    exact lt_of_lt_of_le (ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr (sub_pos.mpr hs'),
      hm.trans_le (measure_mono hsub)⟩) (le_add_self)
  · rw [coordinateLaw,Measure.add_apply,Measure.smul_apply,smul_eq_mul,
      Measure.dirac_apply_of_mem (Metric.mem_ball_self hr),mul_one]
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hs) le_self_add

theorem G_pos (hs : 0 < s) (hs' : s < 1) :
    0 < G w s α σ ↔ α/2 < height w σ := by
  have hc : Continuous (fun x => gain α 1 (sign σ * hidden w x)) :=
    (gain_cont α 1).comp (continuous_const.mul (hidden_cont w))
  constructor
  · contrapose!
    intro h
    apply le_of_eq
    unfold G
    refine Eq.trans (integral_congr_ae ?_) (integral_zero _ ℝ)
    filter_upwards [inputLaw_ae_unit m hs.le hs'.le] with x hx
    simp [gain,relu,max_eq_left (sub_nonpos.mpr ((height_upper hx).trans h))]
  · intro h
    let f := fun x => gain α 1 (sign σ * hidden w x)
    have hn : 0 ≤ f := by
      intro x
      change 0 ≤ gain α 1 (sign σ*hidden w x)
      simp [gain,sq_nonneg]
    have hf : 0 < f (corner w σ) := by
      unfold f
      rw [exact_height]
      simp only [gain,one_ne_zero,if_false,mul_one]
      exact sq_pos_of_pos ((sub_pos.mpr h).trans_le (le_max_right _ _))
    have hu : Function.support f ∈ 𝓝 (corner w σ) :=
      (isOpen_ne_fun hc continuous_const).mem_nhds hf.ne'
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hu
    exact (integral_pos_iff_support_of_nonneg hn (input_integrable hs.le hs'.le hc)).2
      ((corner_ball hs hs' w σ hr).trans_le (measure_mono hsub))

#print axioms G_pos

end
end MAIS.AlignmentFrontier.Tied.Recovery
