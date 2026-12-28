module

public import StructureCompetition.SemiGeometry.PathCover

/-! Auxiliary coordinate neighborhoods for arbitrary finite-dimensional real norms. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology Metric Module
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def coords (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    E ≃L[ℝ] Model (finrank ℝ E) := (fromModel E).symm.toContinuousLinearEquiv

def gap (x y : E) := dist (coords E x) (coords E y)

lemma gap_self (x : E) : gap x x = 0 := dist_self _

lemma gap_nonneg (x y : E) : 0 ≤ gap x y := dist_nonneg

lemma gap_symm (x y : E) : gap x y = gap y x := dist_comm _ _

lemma gap_cont (x : E) : Continuous (fun y => gap y x) :=
  (coords E).continuous.dist continuous_const

lemma gap_nhds {x : E} {r : ℝ} (h : 0 < r) : {y | gap y x < r} ∈ 𝓝 x :=
  (isOpen_lt (gap_cont x) continuous_const).mem_nhds (by change gap x x < r; rwa [gap_self])

lemma gap_small {x : E} {V : Set E} (hv : V ∈ 𝓝 x) :
    ∃ r > (0:ℝ), ∀ y, gap y x < r → y ∈ V := by
  let e := coords E
  have h : e.symm ⁻¹' V ∈ 𝓝 (e x) :=
    e.symm.continuous.continuousAt.preimage_mem_nhds (by rwa [e.symm_apply_apply])
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨r,hr,fun y hy => ?_⟩
  have hy' : e.symm (e y) ∈ V := hh (show e y ∈ ball (e x) r from hy)
  rwa [e.symm_apply_apply] at hy'

omit [FiniteDimensional ℝ F] in
lemma semi_real_dist {x y r : F → ℝ} (hx : IsPoly x) (hy : IsPoly y) (hr : IsPoly r) :
    Semi (fun z => dist (x z) (y z) < r z) := by
  have hn : IsPoly (fun z => -(r z)) := by
    simpa only [zero_sub] using (IsPoly.const 0).sub hr
  exact ((hn.lt (hx.sub hy)).and ((hx.sub hy).lt hr)).congr (by
    intro z
    rw [Real.dist_eq,abs_lt])

omit [FiniteDimensional ℝ F] in
theorem semi_gap {x y : F → E} {r : F → ℝ} (hx : PMap x) (hy : PMap y) (hr : IsPoly r) :
    Semi (fun z => gap (x z) (y z) < r z) := by
  have he := PMap.linear (coords E).toLinearMap
  have h : Semi (fun z => ∀ i, dist (coords E (x z) i) (coords E (y z) i) < r z) :=
    Semi.all_finite (p := fun i z => dist (coords E (x z) i) (coords E (y z) i) < r z)
      (fun i => semi_real_dist ((PMap.proj i).comp (he.comp hx)).scalar
        ((PMap.proj i).comp (he.comp hy)).scalar hr)
  refine (hr.positive.and h).congr ?_
  intro z
  exact ⟨fun ⟨hp,hz⟩ => (dist_pi_lt_iff hp).mpr hz,fun hz =>
    ⟨(gap_nonneg _ _).trans_lt hz,(dist_pi_lt_iff ((gap_nonneg _ _).trans_lt hz)).mp hz⟩⟩

end

end StructureCompetition.SemiGeometry
