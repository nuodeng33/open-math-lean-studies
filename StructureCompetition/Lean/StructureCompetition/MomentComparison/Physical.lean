module

public import StructureCompetition.MomentComparison.Sampling
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-! Retaining the exact mean with physical outputs by taking the interior of their convex hull. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric MeasureTheory
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

theorem interior_closure_convex {S : Set E} (hc : Convex ℝ S) :
    interior (closure S) = interior S := by
  by_cases h : (interior (closure S)).Nonempty
  · apply hc.interior_closure_eq_interior_of_nonempty_interior
    apply hc.interior_nonempty_iff_affineSpan_eq_top.mpr
    have hs := hc.closure.interior_nonempty_iff_affineSpan_eq_top.mp h
    exact top_unique (hs ▸ affineSpan_le.mpr
      (closure_minimal (subset_affineSpan ℝ S) (affineSpan ℝ S).isClosed_of_finiteDimensional))
  exact Set.Subset.antisymm (fun _ hx => (h ⟨_,hx⟩).elim) (interior_mono subset_closure)

namespace Cone

variable {K : Cone E} {p : E} {S : Set E}

def Physical (K : Cone E) (S : Set E) :=
  closure S = K.carrier ∧ ∀ (a : ℝ) {x}, x ∈ S → a • x ∈ S

def actualUnits (S : Set E) := {u ∈ S | ‖u‖ = 1}

omit [FiniteDimensional ℝ E] in
lemma Physical.units_dense (h : Physical K S) : K.units ⊆ closure (actualUnits S) := by
  intro x hx
  have hn : x ≠ 0 := norm_ne_zero_iff.mp (hx.2.trans_ne one_ne_zero)
  have hnorm : ContinuousAt (NormedSpace.normalize (V := E)) x :=
    (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hn)).smul continuousAt_id
  have he : NormedSpace.normalize x = x := by simp [NormedSpace.normalize,hx.2]
  have hy : x ∈ closure S := h.1.symm ▸ hx.1
  rw [_root_.mem_closure_iff]
  intro V hV hxV
  have hv := hnorm.eventually (hV.eventually_mem (he.symm ▸ hxV))
  obtain ⟨z,hz,hzV,hzn⟩ := ((mem_closure_iff_frequently.mp hy).and_eventually
    (hv.and (isOpen_ne_fun continuous_id continuous_const |>.eventually_mem hn))).exists
  exact ⟨NormedSpace.normalize z,hzV,h.2 _ hz,NormedSpace.norm_normalize hzn⟩

lemma Physical.disk_inside (h : Physical K S) : interior K.disk ⊆ convexHull ℝ (actualUnits S) := by
  let B := convexHull ℝ (actualUnits S)
  have hc : Convex ℝ B := convex_convexHull _ _
  have ht : K.disk ⊆ closure B := convexHull_min
    (h.units_dense.trans (closure_mono (subset_convexHull ℝ _))) hc.closure
  exact (interior_mono ht).trans ((interior_closure_convex hc).le.trans interior_subset)

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem Physical.exact_energy (h : Physical K S) (hp : ‖p‖ = 1) {a : ℝ}
    (ha : K.gaugeAt p < a) : a^2 ∈ energies S p := by
  have he := (K.gauge_pos_unit hp).trans ha
  have hh : a⁻¹ • p ∈ interior K.disk := by
    rw [← gauge_lt_one_iff_mem_interior K.disk_convex K.disk_nhds,
      gauge_smul_of_nonneg (inv_pos.mpr he).le,smul_eq_mul,inv_mul_lt_iff₀ he,mul_one]
    exact ha
  obtain ⟨n,u,w,_,hu,hw,hs,hm⟩ := finite_mixture (h.disk_inside hh)
  refine energies_of_mixture hw hs (u := fun i => a • u i) (fun i => h.2 _ (hu i).1)
    (fun i => ?_) ?_
  · rw [norm_smul,(hu i).2,mul_one,Real.norm_of_nonneg he.le]
  simp_rw [smul_comm (w _) a,← Finset.smul_sum,hm,smul_inv_smul₀ he.ne']

theorem Physical.sampling_infimum (h : Physical K S) (hp : ‖p‖ = 1) :
    IsGLB (energies S p) (K.gaugeAt p ^ 2) := by
  constructor
  · rintro _ ⟨μ,hμ,hk,h2,hm,rfl⟩
    refine K.sampling_lower (U := fun x => x) hp continuous_id.aestronglyMeasurable h2 ?_ hm
    filter_upwards [hk] with x hx
    exact h.1 ▸ subset_closure hx
  intro b hb
  by_contra! hlt
  have hh : K.gaugeAt p < Real.sqrt b := (Real.lt_sqrt (K.gauge_pos_unit hp).le).mpr hlt
  obtain ⟨a,ha,hb'⟩ := exists_between hh
  exact ((Real.lt_sqrt ((K.gauge_pos_unit hp).trans ha).le).mp hb').not_ge
    (hb (h.exact_energy hp ha))

end Cone

end

end StructureCompetition.MomentComparison
