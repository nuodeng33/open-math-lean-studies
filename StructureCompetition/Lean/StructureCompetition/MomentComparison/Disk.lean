module

public import StructureCompetition.MomentComparison.Hull

/-! The true atomic ball, its centered inradius and its polar test. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

namespace Cone

variable (K : Cone E) {x p u v : E}

def units := {u : E | u ∈ K.carrier ∧ ‖u‖ = 1}
def disk := convexHull ℝ K.units
def inrad := Real.sqrt (1 - K.error^2)
def gaugeAt := gauge K.disk

lemma inrad_pos : 0 < K.inrad := Real.sqrt_pos.mpr K.denominator_pos
lemma inrad_sq : K.inrad^2 = 1 - K.error^2 := Real.sq_sqrt K.denominator_pos.le

lemma units_compact : IsCompact K.units := by
  have he : K.units = sphere (0:E) 1 ∩ K.carrier := by
    ext x
    simp [units,and_comm]
  rw [he]
  exact (isCompact_sphere _ _).inter_right K.closed

omit [FiniteDimensional ℝ E] in
lemma negative {u : E} (hu : u ∈ K.units) : -u ∈ K.units :=
  ⟨by simpa using K.smul (-1) hu.1,by rw [norm_neg,hu.2]⟩

lemma disk_compact : IsCompact K.disk := compact_hull K.units_compact

omit [FiniteDimensional ℝ E] in
lemma disk_convex : Convex ℝ K.disk := convex_convexHull _ _

omit [FiniteDimensional ℝ E] in
lemma disk_small : K.disk ⊆ closedBall 0 1 := by
  refine convexHull_min ?_ (convex_closedBall _ _)
  exact fun u hu => by rw [mem_closedBall,dist_zero_right,hu.2]

omit [FiniteDimensional ℝ E] in
lemma disk_upper (hv : ∀ u ∈ K.units, |⟪v,u⟫| ≤ 1) {x : E} (hx : x ∈ K.disk) :
    ⟪v,x⟫ ≤ 1 := by
  obtain ⟨ι,_,w,z,hw,hs,hu,rfl⟩ := mem_convexHull_iff_exists_fintype.mp hx
  rw [inner_sum]
  simp only [real_inner_smul_right]
  exact (Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right (hw i)
    ((le_abs_self _).trans (hv _ (hu i))))).trans_eq hs

variable [Nontrivial E]

theorem polar_test :
    x ∈ K.disk ↔ ∀ v : E, (∀ u ∈ K.units, |⟪v,u⟫| ≤ 1) → ⟪v,x⟫ ≤ 1 := by
  refine ⟨fun hx _ hv => K.disk_upper hv hx,?_⟩
  intro h
  by_contra hn
  obtain ⟨f,c,hf,hc⟩ := geometric_hahn_banach_closed_point K.disk_convex K.disk_compact.isClosed hn
  let y := (InnerProductSpace.toDual ℝ E).symm f
  have hy (z : E) : ⟪y,z⟫ = f z := InnerProductSpace.toDual_symm_apply
  have hb (u) (hu : u ∈ K.units) : |f u| < c := by
    have he := hf _ (subset_convexHull ℝ K.units (K.negative hu))
    rw [map_neg] at he
    exact abs_lt.mpr ⟨by linarith,hf _ (subset_convexHull ℝ K.units hu)⟩
  obtain ⟨p,hp,_⟩ := K.worst
  obtain ⟨u,hu,hn,_⟩ := K.direction hp
  have hp' : 0 < c := (abs_nonneg _).trans_lt (hb u ⟨hu,hn⟩)
  have h' := h (c⁻¹ • y) (by
    intro z hz
    rw [real_inner_smul_left,hy,abs_mul,abs_of_pos (inv_pos.mpr hp'),inv_mul_le_iff₀ hp',mul_one]
    exact (hb _ hz).le)
  rw [real_inner_smul_left,hy,inv_mul_le_iff₀ hp',mul_one] at h'
  exact hc.not_ge h'

omit [Nontrivial E] in
theorem polar_radius (hv : ∀ u ∈ K.units, |⟪v,u⟫| ≤ 1) :
    ‖v‖ * K.inrad ≤ 1 := by
  by_cases hn : v = 0
  · simp [hn]
  obtain ⟨u,hu⟩ := K.nearest (NormedSpace.norm_normalize hn)
  have he := pow_le_pow_left₀ (K.miss_nonneg _) (K.miss_le (NormedSpace.norm_normalize hn)) 2
  have hb : K.inrad ≤ |⟪NormedSpace.normalize v,u⟫| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs,inrad_sq]
    linarith [hu.2.2]
  apply le_trans (mul_le_mul_of_nonneg_left hb (norm_nonneg v))
  rw [← Real.norm_of_nonneg (norm_nonneg v),Real.norm_eq_abs,← abs_mul,← real_inner_smul_left,
    NormedSpace.norm_smul_normalize]
  exact hv _ ⟨hu.1,hu.2.1⟩

theorem disk_contains : closedBall 0 K.inrad ⊆ K.disk := by
  intro z hz
  rw [mem_closedBall,dist_zero_right] at hz
  refine K.polar_test.mpr fun v hv => (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
  exact (mul_le_mul_of_nonneg_left hz (norm_nonneg v)).trans (K.polar_radius hv)

lemma disk_nhds : K.disk ∈ 𝓝 0 :=
  Filter.mem_of_superset (closedBall_mem_nhds _ K.inrad_pos) K.disk_contains

lemma gauge_ge (x : E) : ‖x‖ ≤ K.gaugeAt x := by
  simpa [gaugeAt] using le_gauge_of_subset_closedBall (x := x)
    (absorbent_nhds_zero K.disk_nhds) zero_le_one K.disk_small

lemma gauge_le (x : E) : K.inrad * K.gaugeAt x ≤ ‖x‖ :=
  mul_gauge_le_norm (ball_subset_closedBall.trans K.disk_contains)

end Cone

end

end StructureCompetition.MomentComparison
