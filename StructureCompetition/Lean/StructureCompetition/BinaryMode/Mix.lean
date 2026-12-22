module

public import StructureCompetition.BinaryMode.ReplaceRow

/-! A two-row rotation with a rational parameter for the tangent slope. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

theorem local_slope {a b : ℝ} (h : ∀ᶠ t : ℝ in 𝓝 0, t*a+t^2*b≤0) : a=0 ∧ b≤0 := by
  have slope : ∀ᶠ t : ℝ in 𝓝 0, t*(a+t*b)≤0 := by
    filter_upwards [h] with t ht
    linarith only [ht]
  have cont : Continuous (fun t : ℝ => a+t*b) := by fun_prop
  have neg : ∀ᶠ t : ℝ in 𝓝[<] 0, t<0 := self_mem_nhdsWithin
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  have he : a=0 := by
    rcases lt_trichotomy a 0 with hn|hz|hp
    · have ev := cont.continuousAt.eventually (gt_mem_nhds (by
        simpa using hn : (fun t : ℝ => a+t*b) 0 < 0))
      obtain ⟨t,ht,he,hm⟩ := (neg.and
        ((ev.filter_mono nhdsWithin_le_nhds).and (slope.filter_mono nhdsWithin_le_nhds))).exists
      exact (hm.not_gt (mul_pos_of_neg_of_neg ht he)).elim
    · exact hz
    have ev := cont.continuousAt.eventually (lt_mem_nhds (by
      simpa using hp : 0 < (fun t : ℝ => a+t*b) 0))
    obtain ⟨t,ht,he,hm⟩ := (pos.and
      ((ev.filter_mono nhdsWithin_le_nhds).and (slope.filter_mono nhdsWithin_le_nhds))).exists
    exact (hm.not_gt (mul_pos ht he)).elim
  obtain ⟨t,ht,hm⟩ := (pos.and
    (h.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨he,?_⟩
  rw [he,mul_zero,zero_add] at hm
  exact nonpos_of_mul_nonpos_right hm (sq_pos_of_pos (show 0<t from ht))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def mix (x y : E) (t : ℝ) := (Real.sqrt (1+t^2))⁻¹ • (x+t • y)

theorem mix_zero (x y : E) : mix x y 0=x := by simp [mix]

theorem mix_continuous (x y : E) : Continuous (mix x y) := by
  unfold mix
  fun_prop (disch := intro t; positivity)

theorem mix_sq (x y : E) (t : ℝ) :
    (1+t^2)*‖mix x y t‖^2=‖x‖^2+t*(2*⟪x,y⟫)+t^2*‖y‖^2 := by
  rw [mix,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,
    Real.sq_sqrt (by positivity),←mul_assoc,mul_inv_cancel₀ (by positivity),one_mul,
    norm_add_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

theorem mix_pair_bound (x y z : E) (t : ℝ) :
    ⟪mix x y t,z⟫^2 ≤ ⟪x,z⟫^2+⟪y,z⟫^2 := by
  rw [mix,real_inner_smul_left,inner_add_left,real_inner_smul_left,mul_pow,inv_pow,
    Real.sq_sqrt (by positivity),inv_mul_le_iff₀ (by positivity)]
  linarith only [sq_nonneg (t*⟪x,z⟫-⟪y,z⟫)]

end
end StructureCompetition.BinaryMode
