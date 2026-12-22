module

public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic

/-! Readout cones and the actual distance on the Euclidean sphere. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Cone (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  carrier : Set E
  closed : IsClosed carrier
  smul : ∀ (a : ℝ) {x}, x ∈ carrier → a • x ∈ carrier
  spans : Submodule.span ℝ carrier = ⊤

namespace Cone

variable (K : Cone E) {x u : E}

def miss (x : E) := infDist x K.carrier
def error := sSup (K.miss '' sphere 0 1)
def ratio := K.error^2 / (1-K.error^2)

def Near (x u : E) : Prop :=
  u ∈ K.carrier ∧ ‖u‖ = 1 ∧ K.miss x ^ 2 + ⟪x,u⟫ ^ 2 = 1

lemma miss_nonneg (x : E) : 0 ≤ K.miss x := infDist_nonneg

lemma error_nonneg : 0 ≤ K.error :=
  Real.sSup_nonneg (by rintro _ ⟨x,_,rfl⟩; exact K.miss_nonneg x)

lemma miss_continuous : Continuous K.miss := continuous_infDist_pt _

lemma direction (hx : ‖x‖ = 1) : ∃ u ∈ K.carrier, ‖u‖ = 1 ∧ ⟪x,u⟫ ≠ 0 := by
  have h : ∃ w ∈ K.carrier, ⟪x,w⟫ ≠ 0 := by
    by_contra! h
    have hh (v : E) (hv : v ∈ Submodule.span ℝ K.carrier) : ⟪x,v⟫ = 0 := by
      induction hv using Submodule.span_induction with
      | mem z hz => exact h z hz
      | zero => exact inner_zero_right _
      | add _ _ _ _ hl hr => rw [inner_add_right,hl,hr,add_zero]
      | smul _ _ _ hz => rw [real_inner_smul_right,hz,mul_zero]
    have he := hh x (by rw [K.spans]; trivial)
    rw [real_inner_self_eq_norm_sq,hx] at he
    norm_num at he
  obtain ⟨w,hw,hne⟩ := h
  have nz : w ≠ 0 := by rintro rfl; simp at hne
  refine ⟨NormedSpace.normalize w,K.smul _ hw,NormedSpace.norm_normalize nz,?_⟩
  intro he
  apply hne
  rw [← NormedSpace.norm_smul_normalize w,real_inner_smul_right,he,mul_zero]

lemma line_distance (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) (a : ℝ) :
    dist x (a • u)^2 + ⟪x,u⟫^2 = 1 + (a-⟪x,u⟫)^2 := by
  rw [dist_eq_norm,norm_sub_sq_real,real_inner_smul_right,norm_smul,hx,hu,
    Real.norm_eq_abs,mul_one,sq_abs]
  ring

theorem distance_bound (hx : ‖x‖ = 1) (hu : u ∈ K.carrier) (hn : ‖u‖ = 1) :
    K.miss x^2 + ⟪x,u⟫^2 ≤ 1 := by
  have h : K.miss x ≤ dist x (⟪x,u⟫ • u) := infDist_le_dist_of_mem (K.smul _ hu)
  refine (add_le_add_left (pow_le_pow_left₀ (K.miss_nonneg _) h 2) _).trans ?_
  rw [line_distance hx hn,sub_self]
  norm_num

theorem miss_lt (hx : ‖x‖ = 1) : K.miss x < 1 := by
  obtain ⟨u,hu,hn,hne⟩ := K.direction hx
  nlinarith [K.distance_bound hx hu hn,sq_pos_of_ne_zero hne]

variable [FiniteDimensional ℝ E]

theorem nearest (hx : ‖x‖ = 1) : ∃ u, K.Near x u := by
  obtain ⟨w,hw,_⟩ := K.direction hx
  obtain ⟨y,hy,he⟩ := K.closed.exists_infDist_eq_dist ⟨w,hw⟩ x
  change K.miss x = dist x y at he
  have yn : y ≠ 0 := by
    rintro rfl
    rw [dist_zero_right,hx] at he
    exact (K.miss_lt hx).ne he
  have hm : NormedSpace.normalize y ∈ K.carrier := K.smul _ hy
  have hn := NormedSpace.norm_normalize yn
  refine ⟨_,hm,hn,le_antisymm (K.distance_bound hx hm hn) ?_⟩
  rw [he]
  simpa only [NormedSpace.norm_smul_normalize] using
    (le_trans (le_add_of_nonneg_right (sq_nonneg (‖y‖-⟪x,NormedSpace.normalize y⟫)))
      (line_distance hx hn ‖y‖).symm.le)

theorem miss_le (hx : ‖x‖ = 1) : K.miss x ≤ K.error :=
  le_csSup ((isCompact_sphere 0 1).image K.miss_continuous).bddAbove
    ⟨_,by simpa [mem_sphere] using hx,rfl⟩

theorem worst [Nontrivial E] : ∃ x : E, ‖x‖ = 1 ∧ K.miss x = K.error := by
  have ne : (sphere (0:E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨x,hx,h⟩ := (isCompact_sphere _ _).exists_isMaxOn ne K.miss_continuous.continuousOn
  have hn : ‖x‖ = 1 := by simpa [mem_sphere] using hx
  refine ⟨x,hn,le_antisymm (K.miss_le hn) (csSup_le (ne.image _) ?_)⟩
  rintro _ ⟨z,hz,rfl⟩
  exact h hz

theorem error_lt : K.error < 1 := by
  rcases subsingleton_or_nontrivial E with h|h
  · have he : sphere (0:E) 1 = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x
      simp [Subsingleton.elim x 0]
    simp [error,he]
  obtain ⟨x,hx,eq⟩ := K.worst
  exact eq ▸ K.miss_lt hx

lemma denominator_pos : 0 < 1 - K.error^2 := by
  nlinarith [K.error_nonneg,K.error_lt]

lemma ratio_nonneg : 0 ≤ K.ratio := div_nonneg (sq_nonneg _) K.denominator_pos.le

end Cone

end

end StructureCompetition.MomentComparison
