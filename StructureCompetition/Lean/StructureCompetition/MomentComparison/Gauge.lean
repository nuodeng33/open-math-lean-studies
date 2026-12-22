module

public import StructureCompetition.MomentComparison.Disk

/-! The maximum squared gauge is attained at every worst unit direction. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [Nontrivial E]

namespace Cone

variable (K : Cone E) {p : E}

lemma gauge_pos_unit (hp : ‖p‖ = 1) : 0 < K.gaugeAt p :=
  (show 0 < ‖p‖ from hp.symm ▸ zero_lt_one).trans_le (K.gauge_ge _)

theorem gauge_in_disk (hp : ‖p‖ = 1) : (K.gaugeAt p)⁻¹ • p ∈ K.disk := by
  rw [← K.disk_compact.isClosed.closure_eq,← gauge_le_one_iff_mem_closure K.disk_convex K.disk_nhds,
    gauge_smul_of_nonneg (inv_pos.mpr (K.gauge_pos_unit hp)).le,smul_eq_mul]
  exact (inv_mul_cancel₀ (K.gauge_pos_unit hp).ne').le

theorem gauge_bound (hp : ‖p‖ = 1) : K.gaugeAt p ≤ K.inrad⁻¹ := by
  rw [← one_div,le_div_iff₀ K.inrad_pos,mul_comm]
  exact (K.gauge_le p).trans_eq hp

theorem gauge_worst (hp : ‖p‖ = 1) (hw : K.miss p = K.error) : K.gaugeAt p = K.inrad⁻¹ := by
  have h : ∀ u ∈ K.units, |⟪K.inrad⁻¹ • p,u⟫| ≤ 1 := by
    intro u hu
    rw [real_inner_smul_left,abs_mul,abs_of_pos (inv_pos.mpr K.inrad_pos),
      inv_mul_le_iff₀ K.inrad_pos,mul_one]
    apply le_of_sq_le_sq _ K.inrad_pos.le
    rw [sq_abs,inrad_sq,← hw]
    linarith [K.distance_bound hp hu.1 hu.2]
  have hi := K.disk_upper h (K.gauge_in_disk hp)
  rw [real_inner_smul_right,real_inner_smul_left,real_inner_self_eq_norm_sq,hp,one_pow,
     mul_one,inv_mul_le_iff₀ (K.gauge_pos_unit hp),mul_one] at hi
  exact le_antisymm (K.gauge_bound hp) hi

omit [Nontrivial E] in
lemma inverse_radius : (K.inrad⁻¹)^2 = 1 + K.ratio := by
  rw [inv_pow,inrad_sq,ratio]
  have := K.denominator_pos
  field_simp
  ring

theorem gauge_sq_le (hp : ‖p‖ = 1) : K.gaugeAt p ^ 2 ≤ 1 + K.ratio := by
  rw [← inverse_radius]
  exact pow_le_pow_left₀ (K.gauge_pos_unit hp).le (K.gauge_bound hp) _

theorem maximum_gauge :
    IsGreatest {z : ℝ | ∃ p : E, ‖p‖ = 1 ∧ K.gaugeAt p ^ 2 = z} (1/(1-K.error^2)) := by
  have he : 1/(1-K.error^2) = 1 + K.ratio := by
    rw [← K.inverse_radius,inv_pow,K.inrad_sq,one_div]
  rw [he]
  obtain ⟨p,hp,hw⟩ := K.worst
  refine ⟨⟨p,hp,by rw [K.gauge_worst hp hw,K.inverse_radius]⟩,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  exact K.gauge_sq_le hq

theorem gauge_mixture (hp : ‖p‖ = 1) :
    ∃ (n : ℕ) (v : Fin n → E) (w : Fin n → ℝ), n ≤ Module.finrank ℝ (E × ℝ) ∧
      (∀ i, v i ∈ K.units) ∧ (∀ i, 0 ≤ w i) ∧
      ∑ i, w i = 1 ∧ ∑ i, w i • v i = (K.gaugeAt p)⁻¹ • p :=
  finite_mixture (K.gauge_in_disk hp)

end Cone

end

end StructureCompetition.MomentComparison
