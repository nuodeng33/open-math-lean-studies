module

public import StructureCompetition.MomentComparison.DualBound

/-! Exact dual maximum, and its two norm-bounded versions. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def outer (p : E) : Op E := InnerProductSpace.rankOne ℝ p p

@[simp] lemma outer_apply (p x : E) : outer p x = ⟪p,x⟫ • p :=
  InnerProductSpace.rankOne_apply _ _ _

lemma quad_outer (p x : E) : quad (outer p) x = ⟪p,x⟫^2 := by
  rw [quad,outer_apply,real_inner_smul_left,sq]

lemma quad_scale (Q : Op E) (a : ℝ) (x : E) : quad (a • Q) x = a * quad Q x :=
  real_inner_smul_left _ _ _

variable [FiniteDimensional ℝ E]

lemma outer_self (p : E) : IsSelfAdjoint (outer p) :=
  (ContinuousLinearMap.star_eq_adjoint _).trans (InnerProductSpace.adjoint_rankOne _ _)

lemma Dual.self {K : Cone E} {Q : Op E} (h : Dual K Q) : IsSelfAdjoint Q :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr h.1

namespace Cone

variable (K : Cone E) {p x : E}

def candidate (p : E) : Op E := 1 - (1/(1-K.error^2)) • outer p

omit [FiniteDimensional ℝ E] in
lemma candidate_quad (p x : E) :
    quad (K.candidate p) x = ‖x‖^2 - ⟪p,x⟫^2 / (1-K.error^2) := by
  change ⟪x - (1/(1-K.error^2)) • outer p x,x⟫ = _
  rw [inner_sub_left,real_inner_self_eq_norm_sq,real_inner_smul_left,outer_apply,real_inner_smul_left]
  ring

lemma candidate_self (p : E) : IsSelfAdjoint (K.candidate p) :=
  (show IsSelfAdjoint (1 : Op E) from star_one _).sub (IsSelfAdjoint.smul (by rfl) (outer_self _))

theorem candidate_dual (hp : ‖p‖ = 1) (hw : K.miss p = K.error) :
    Dual K (K.candidate p) := by
  refine ⟨(K.candidate_self p).isSymmetric,?_,?_⟩
  · intro x hx
    by_cases he : x = 0
    · simp [he,quad]
    rw [quad_normalize]
    refine mul_nonneg (sq_nonneg _) ?_
    have h := K.distance_bound hp (show NormedSpace.normalize x ∈ K.carrier from K.smul _ hx)
      (NormedSpace.norm_normalize he)
    rw [hw] at h
    rw [candidate_quad,NormedSpace.norm_normalize he,sub_nonneg,div_le_iff₀ K.denominator_pos]
    linarith
  · intro x
    rw [candidate_quad,one_mul]
    exact sub_le_self _ (div_nonneg (sq_nonneg _) K.denominator_pos.le)

lemma ratio_mul : K.ratio * (1-K.error^2) = K.error^2 :=
  div_mul_cancel₀ _ K.denominator_pos.ne'

theorem candidate_value (hp : ‖p‖ = 1) : quad (K.candidate p) p = - K.ratio := by
  rw [candidate_quad,real_inner_self_eq_norm_sq,hp,ratio]
  have := K.denominator_pos
  field_simp
  ring

theorem dual_op_le {Q : Op E} (h : Dual K Q) : ‖Q‖ ≤ max K.ratio 1 := by
  refine op_le h.self (le_trans zero_le_one (le_max_right _ _)) fun x => abs_le.mpr ⟨?_,?_⟩
  · have he := lower_quad h.self h.2.1 zero_le_one h.2.2 x
    rw [mul_one,neg_mul] at he
    exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))) he
  · exact (h.2.2 x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

lemma ratio_le_one (h : K.error^2 ≤ 1/2) : K.ratio ≤ 1 := by
  rw [ratio,div_le_iff₀ K.denominator_pos]
  linarith

theorem candidate_norm (hp : ‖p‖ = 1) (hw : K.miss p = K.error)
    (h : K.error^2 ≤ 1/2) : ‖K.candidate p‖ ≤ 1 := by
  simpa [max_eq_right (K.ratio_le_one h)] using K.dual_op_le (K.candidate_dual hp hw)

def scaled (p : E) : Op E := (1-K.error^2) • K.candidate p

theorem scaled_properties (hp : ‖p‖ = 1) (hw : K.miss p = K.error) :
    IsSelfAdjoint (K.scaled p) ∧ PositiveOn K (K.scaled p) ∧
    ‖K.scaled p‖ ≤ 1 ∧ quad (K.scaled p) p = - K.error^2 := by
  have h := K.candidate_dual hp hw
  refine ⟨IsSelfAdjoint.smul (by rfl) h.self,?_,?_,?_⟩
  · intro x hx
    rw [scaled,quad_scale]
    exact mul_nonneg K.denominator_pos.le (h.2.1 _ hx)
  · rw [scaled,norm_smul,Real.norm_of_nonneg K.denominator_pos.le,mul_comm]
    refine (mul_le_mul_of_nonneg_right (K.dual_op_le h) K.denominator_pos.le).trans ?_
    rw [max_mul_of_nonneg _ _ K.denominator_pos.le,K.ratio_mul]
    exact max_le (by linarith [K.denominator_pos]) (by linarith [sq_nonneg K.error])
  · rw [scaled,quad_scale,K.candidate_value hp,mul_neg,mul_comm,K.ratio_mul]

variable [Nontrivial E]

theorem candidate_least (hp : ‖p‖ = 1) (hw : K.miss p = K.error) :
    least (K.candidate p) = -K.ratio := by
  have h := K.candidate_dual hp hw
  refine le_antisymm ((least_le _ hp).trans_eq (K.candidate_value hp)) ?_
  simpa using lower_bound h.self h.2.1 zero_le_one h.2.2

theorem dual_max :
    IsGreatest {t | ∃ Q, Dual K Q ∧ t = -least Q} K.ratio := by
  obtain ⟨p,hp,hw⟩ := K.worst
  refine ⟨⟨K.candidate p,K.candidate_dual hp hw,by rw [K.candidate_least hp hw,neg_neg]⟩,?_⟩
  rintro _ ⟨Q,h,rfl⟩
  rw [neg_le]
  simpa using lower_bound h.self h.2.1 zero_le_one h.2.2

theorem dual_max_unit (h : K.error^2 ≤ 1/2) :
    IsGreatest {t | ∃ Q, Dual K Q ∧ ‖Q‖ ≤ 1 ∧ t = -least Q} K.ratio := by
  obtain ⟨p,hp,hw⟩ := K.worst
  refine ⟨⟨K.candidate p,K.candidate_dual hp hw,K.candidate_norm hp hw h,
    by rw [K.candidate_least hp hw,neg_neg]⟩,?_⟩
  rintro _ ⟨Q,hq,_,rfl⟩
  exact K.dual_max.2 ⟨Q,hq,rfl⟩

end Cone

end

end StructureCompetition.MomentComparison
