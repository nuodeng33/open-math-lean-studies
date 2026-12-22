module

public import StructureCompetition.MomentComparison.Second

/-! Equality between the squared atomic gauge and the minimum trace of a dominating moment. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

namespace Cone

variable (K : Cone E) {p v u : E} {Z : Sym E}

omit [FiniteDimensional ℝ E] in
lemma polar_output (hv : ∀ y ∈ K.units, |⟪v,y⟫| ≤ 1) (hu : u ∈ K.carrier) :
    |⟪v,u⟫| ≤ ‖u‖ := by
  by_cases hn : u = 0
  · simp [hn]
  have hh := hv (NormedSpace.normalize u) ⟨K.smul _ hu,NormedSpace.norm_normalize hn⟩
  calc
    _ = |⟪v,‖u‖ • NormedSpace.normalize u⟫| := by rw [NormedSpace.norm_smul_normalize]
    _ ≤ ‖u‖ := by
      rw [real_inner_smul_right,abs_mul,abs_of_nonneg (norm_nonneg _)]
      exact mul_le_of_le_one_right (norm_nonneg _) hh

lemma polar_moment (hv : ∀ y ∈ K.units, |⟪v,y⟫| ≤ 1) (hz : Z ∈ K.moments) :
    quad Z v ≤ tr Z := by
  obtain ⟨n,f,_,hf,rfl⟩ := K.finite_moments hz
  rw [quad_sum,map_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [atom_val,quad_outer,real_inner_comm,tr_atom,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (K.polar_output hv (hf i)) 2

lemma dominates_trace (hp : ‖p‖ = 1) (hd : PSD (Z-atom p)) : 1 ≤ tr Z := by
  have h := hd.trace
  rw [map_sub,tr_atom,hp,one_pow,sub_nonneg] at h
  exact h

variable [Nontrivial E]

theorem gauge_lower (hp : ‖p‖ = 1) (hz : Z ∈ K.moments) (hd : PSD (Z-atom p)) :
    K.gaugeAt p ^ 2 ≤ tr Z := by
  have ht : 0 < tr Z := zero_lt_one.trans_le (dominates_trace hp hd)
  have hr := Real.sqrt_pos.mpr ht
  have hb : (Real.sqrt (tr Z))⁻¹ • p ∈ K.disk := by
    apply K.polar_test.mpr
    intro v hv
    have h := hd v
    rw [quad_sub,atom_val,quad_outer,sub_nonneg,real_inner_comm v p] at h
    rw [real_inner_smul_right,inv_mul_le_iff₀ hr,mul_one]
    exact Real.le_sqrt_of_sq_le (h.trans (K.polar_moment hv hz))
  have hg := gauge_le_one_of_mem hb
  rw [gauge_smul_of_nonneg (inv_pos.mpr hr).le,smul_eq_mul,inv_mul_le_iff₀ hr,mul_one] at hg
  exact (pow_le_pow_left₀ (K.gauge_pos_unit hp).le hg 2).trans_eq (Real.sq_sqrt ht.le)

theorem best_noise (hp : ‖p‖ = 1) :
    IsLeast {t : ℝ | ∃ Z ∈ K.moments, PSD (Z-atom p) ∧ tr Z = t} (K.gaugeAt p ^ 2) := by
  obtain ⟨n,u,w,_,hu,hw,hs,he⟩ := K.gauge_mixture hp
  have h := second_known hw hs hu (K.gauge_pos_unit hp).ne' he
  refine ⟨⟨_,h⟩,?_⟩
  rintro _ ⟨Z,hz,hd,rfl⟩
  exact K.gauge_lower hp hz hd

end Cone

end

end StructureCompetition.MomentComparison
