import RankCompetition.TR05.Measurable

/-! A finite closed cover for the actual CP addition problem.
The assertion localizes divergence to the closure of the outputs of a
single path-connected open strategy, relative to the computation space. -/

set_option autoImplicit false
noncomputable section

open StructureCompetition StructureCompetition.RealProjection
  StructureCompetition.SemiGeometry NLA.Statements.TR06
open Set MeasureTheory
open scoped ENNReal
namespace RankCompetition.TR05

variable {d r : ℕ} {n : Fin d → ℕ}

def tuples (n : Fin d → ℕ) (r : ℕ) : Set (Fin r → Tensor n ℝ) :=
  {f | ∀ i, RankOne (f i)}

def assemble (f : tuples n r) : Tensor n ℝ := ∑ i, f.val i

abbrev Region (n : Fin d → ℕ) (r : ℕ) :=
  ConnectedComponents (robustLocus (assemble (n:=n) (r:=r)))

def reach (c : Region n r) :=
  closure (assemble '' componentSet (assemble (n:=n) (r:=r)) c)

theorem graph_semi (n : Fin d → ℕ) (r : ℕ) :
    Semi (fun z => z ∈ Diagram (Subtype.val : tuples n r → Fin r → Tensor n ℝ) assemble) := by
  have h : Semi (fun z => z ∈ tuples n r) :=
    Semi.all_finite (p := fun i (f : Fin r → Tensor n ℝ) => RankOne (f i))
      (fun i => semi_rankOne (PMap.proj i))
  exact polynomial_diagram h (psum PMap.id)

theorem component_finite (n : Fin d → ℕ) (r : ℕ) : Finite (Region n r) :=
  robust_finite Topology.IsEmbedding.subtypeVal (graph_semi n r)

theorem smooth_covered (n : Fin d → ℕ) (r : ℕ) :
    {A | SmoothIdentifiable n r A} ⊆ ⋃ c : Region n r, reach c := by
  have hc : Continuous (assemble (n:=n) (r:=r)) := by unfold assemble; fun_prop
  have he : (⋃ c : Region n r, reach c) = closure (range (assemble (n:=n) (r:=r))) :=
    closed_cover Topology.IsEmbedding.subtypeVal hc (graph_semi n r)
  rw [he]
  intro A h
  obtain ⟨f,hf,_⟩ := h.2.2
  exact subset_closure ⟨⟨f,hf.1⟩,hf.2⟩

/-- Finite branching cannot by itself cause divergence. The restriction
here is to the *closed output set*, the convention in Chapter 7. -/
theorem one_region (ht : ordinaryIntegral n r = ⊤) :
    ∃ c : Region n r, IsOpen (componentSet (assemble (n:=n) (r:=r)) c) ∧
      IsPathConnected (componentSet (assemble (n:=n) (r:=r)) c) ∧
      (∫⁻ A in reach c, condition r A * GaussianWeight A ∂InducedVolume n r) = ⊤ := by
  have := component_finite n r
  let _ := Fintype.ofFinite (Region n r)
  let w := fun A : Tensor n ℝ => condition r A * GaussianWeight A
  have hc : (InducedVolume n r).restrict (⋃ c : Region n r, reach c) = InducedVolume n r := by
    unfold InducedVolume
    have hm : MeasurableSet (⋃ c : Region n r, reach c) :=
      MeasurableSet.iUnion fun _ => isClosed_closure.measurableSet
    rw [Measure.restrict_restrict hm,
      inter_eq_self_of_subset_right (smooth_covered n r)]
  have hj := lintegral_iUnion_le (μ:=InducedVolume n r) (reach (n:=n) (r:=r)) w
  rw [hc,tsum_fintype] at hj
  have he : ∑ c : Region n r, (∫⁻ A in reach c, w A ∂InducedVolume n r) = ⊤ :=
    top_unique (ht.ge.trans hj)
  by_contra h
  refine (ENNReal.sum_ne_top.mpr ?_) he
  intro c _ hx
  have hs := robust_component Topology.IsEmbedding.subtypeVal (graph_semi n r) c
  exact h ⟨c,hs.1,hs.2,hx⟩

end RankCompetition.TR05
