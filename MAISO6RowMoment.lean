module

public import MAISO6Core

@[expose] public section

/-! Uniform one-neuron negative moment on translates: the exponent can be
arbitrarily close to one, and the scale is exactly the normal's norm. -/
namespace MAIS.O6
noncomputable section
open MeasureTheory Filter Topology Metric Set
open scoped ENNReal
variable {p : ℕ} {I : Type} {α δ : ℝ}
  (μ : Measure (InputPair p)) [μ.IsAddHaarMeasure]
  {e : Feature p} {z : Core I p}

def rowCost (α δ R : ℝ) := 1 +
  (pairCost α)^2 * invpow α δ * μ (ball 0 (R+δ⁻¹+δ⁻¹))

theorem rowCost_finite (ha' : α < 1) (hd : 0 < δ) (R : ℝ) :
    rowCost μ α δ R ≠ ∞ := by
  apply ENNReal.add_ne_top.mpr
  refine ⟨ENNReal.one_ne_top,ENNReal.mul_ne_top ?_ measure_ball_lt_top.ne⟩
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (pairCost_finite ha'))
    (invpow_ne_top _ hd.ne')

theorem Q_cont (e : Feature p) : Continuous (Q e) := by
  unfold Q B pre
  fun_prop

theorem viable_moment (ha : 0 < α) (ha' : α < 1) (hd : 0 < δ)
    (hv : Viable δ e) (R : ℝ) (h : InputPair p) :
    (∫⁻ w in ball 0 R, invpow α (Q e (h+w)) ∂μ) ≤ rowCost μ α δ R := by
  obtain ⟨u,v,hq,hg,hu,hv⟩ := hv
  have hb (t : InputPair p) (ht : δ * ‖t‖ < 1) : ‖t‖ ≤ δ⁻¹ := by
    rw [← one_div,le_div_iff₀ hd,mul_comm]
    exact ht.le
  have hm := ((invpow_cont α).comp ((Q_cont e).comp
    (continuous_const.add continuous_id : Continuous (fun t => h+t)))).measurable
  refine (average_plane μ u v R hm (hb u hu) (hb v hv)).trans ?_
  unfold rowCost
  refine le_trans ?_ (le_add_self)
  rw [←setLIntegral_const]
  apply lintegral_mono
  intro w
  simp only [Function.comp_def,Pi.add_apply]
  simp_rw [←add_assoc,expand_Q]
  have hk := abs_pos.mp (Real.sqrt_pos.mp (hd.trans hg))
  exact (plane_moment ha ha' hq hk _ _ _).trans (mul_le_mul_of_nonneg_left
    (invpow_mono ha.le (by rw [abs_of_pos hd,abs_of_pos (hd.trans hg)]; exact hg.le)) bot_le)

theorem pairing_smul_left (t : ℝ) (e a : Feature p) :
    pairing (t • e) a = t * pairing e a := by
  simp [pairing,mul_assoc,Finset.mul_sum]

theorem row_moment (ha : 0 < α) (ha' : α < 1) (hd : 0 < δ)
    (hz : Separated δ z) (ho : Perp z e) (R : ℝ) (h : InputPair p) :
    (∫⁻ w in ball 0 R, invpow α (Q e (h+w)) ∂μ) ≤
      rowCost μ α δ R * invpow α ‖e‖ := by
  by_cases he : e = 0
  · rw [he,norm_zero,invpow_zero ha,ENNReal.mul_top]
    · exact le_top
    · unfold rowCost
      simp
  have hn : ‖e‖ ≠ 0 := norm_ne_zero_iff.mpr he
  let e' := ‖e‖⁻¹ • e
  have hu : ‖e'‖ = 1 := by
    simp [e',norm_smul,hn]
  have ho' : Perp z e' := fun i => by rw [pairing_smul_left,ho i,mul_zero]
  have hh (w : InputPair p) : Q e w = ‖e‖ * Q e' w := by
    rw [Q_eq,Q_eq,pairing_smul_left,←mul_assoc,mul_inv_cancel₀ hn,one_mul]
  simp_rw [hh,invpow_mul]
  rw [lintegral_const_mul' _ _ (invpow_ne_top _ hn),mul_comm]
  exact mul_le_mul_of_nonneg_right (viable_moment μ ha ha' hd (hz e' hu ho') R h) bot_le

#print axioms row_moment
#print axioms rowCost_finite
end
end MAIS.O6
