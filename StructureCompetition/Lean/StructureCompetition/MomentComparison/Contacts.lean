module

public import StructureCompetition.MomentComparison.Extremal

/-! Equality forces all least directions and all their contacts, without choosing a unique history. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] {Q : Op E} {a : ℝ} {x u : E}

/-- A lower quadratic bound saturated by an arbitrary, possibly zero, vector. -/
lemma lower_eigen (hs : IsSelfAdjoint Q) (hl : ∀ z, a * ‖z‖^2 ≤ quad Q z)
    (he : quad Q x = a * ‖x‖^2) : Q x = a • x := by
  by_cases hz : x = 0
  · simp [hz]
  have hn := NormedSpace.norm_normalize hz
  have h : quad Q (NormedSpace.normalize x) = a := by
    rw [quad_normalize,mul_comm a] at he
    exact mul_left_cancel₀ (by positivity : ‖x‖^2 ≠ 0) he
  have g := eigen_at_min hs hn (by
    intro z hzn
    rw [h]
    simpa [hzn] using hl z)
  rw [h] at g
  calc
    Q x = Q (‖x‖ • NormedSpace.normalize x) := by rw [NormedSpace.norm_smul_normalize]
    _ = a • x := by rw [map_smul,g,smul_comm,NormedSpace.norm_smul_normalize]

lemma upper_eigen (hs : IsSelfAdjoint Q) (hu : Upper Q a)
    (he : quad Q x = a * ‖x‖^2) : Q x = a • x := by
  have n (y : E) : quad (-Q) y = -quad Q y := inner_neg_left _ _
  have h := lower_eigen hs.neg (a := -a) (by
    intro z
    rw [n,neg_mul]
    exact neg_le_neg (hu z)) (x := x) (by rw [n,he,neg_mul])
  simpa using h

namespace Cone

variable {K : Cone E}

lemma contact_bound {b : ℝ} (hs : IsSelfAdjoint Q) (hp : PositiveOn K Q)
    (hu : Upper Q b) (hb : 0 < b) (hx : ‖x‖ = 1)
    (he : Q x = -(K.ratio*b) • x) (hn : K.Near x u) :
    K.miss x = K.error ∧ quad Q u = 0 ∧ Q (orthPart x u) = b • orthPart x u := by
  have eq : -(K.ratio*b)*(1-K.error^2) + b*K.error^2 = 0 := by
    linear_combination -b * K.ratio_mul
  have h := point_bound hs.isSymmetric hp hu hx he hn
  have hi : K.error^2 ≤ K.miss x^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < b + K.ratio*b from
      add_pos_of_pos_of_nonneg hb (mul_nonneg K.ratio_nonneg hb.le))
    nlinarith only [eq,h]
  have hw : K.miss x = K.error := le_antisymm (K.miss_le hx)
    (by nlinarith [K.miss_nonneg x])
  have e : ⟪x,u⟫^2 = 1-K.error^2 := by rw [← hw]; linarith [hn.2.2]
  have hv := hu (orthPart x u)
  have hv' : ‖orthPart x u‖^2 = K.error^2 := by rw [part_norm hx hn.2.1,e]; ring
  rw [hv'] at hv
  have hh := split_quad hs.isSymmetric hx he u
  rw [e] at hh
  have hz : quad Q u = 0 := le_antisymm (by linarith only [hv,hh,eq]) (hp _ hn.1)
  refine ⟨hw,hz,upper_eigen hs hu ?_⟩
  rw [hv']
  linarith only [hz,hh,eq]

theorem dual_equality (h : Dual K Q) (heq : least Q = -K.ratio)
    (hx : ‖x‖ = 1) (he : Q x = least Q • x) :
    K.miss x = K.error ∧ ∀ u, K.Near x u →
      quad Q u = 0 ∧ Q (orthPart x u) = orthPart x u := by
  have h' (u : E) (hu : K.Near x u) := contact_bound h.self h.2.1 h.2.2 zero_lt_one hx
    (by rwa [mul_one,← heq]) hu
  obtain ⟨u,hu⟩ := K.nearest hx
  exact ⟨(h' _ hu).1,fun z hz => by simpa using (h' z hz).2⟩

lemma candidate_zero_iff (hw : K.miss x = K.error) (hu : u ∈ K.carrier) (hn : ‖u‖ = 1) :
    quad (K.candidate x) u = 0 ↔ K.Near x u := by
  rw [candidate_quad,hn,sub_eq_zero,eq_div_iff K.denominator_pos.ne',Near,hw]
  exact ⟨fun h => ⟨hu,hn,by linarith⟩,fun h => by linarith [h.2.2]⟩

end Cone

end

end StructureCompetition.MomentComparison
