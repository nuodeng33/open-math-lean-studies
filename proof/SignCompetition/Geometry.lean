module

public import SignCompetition.Algebra
public import StructureCompetition.SemiGeometry.Images

/-! The original compiler has a semialgebraic graph without any
hypothesis on its Jacobian or on boundedness of the coefficients. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Topology StructureCompetition RealProjection SemiGeometry

namespace SignCompetition

theorem graph_id {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} (hf : PMap f) : Semi (fun z => z ∈ Diagram id f) := by
  refine (semi_eq (hf.comp PMap.snd) PMap.fst).congr ?_
  rintro ⟨y, x⟩
  change f x = y ↔ _
  constructor
  · rintro rfl
    exact ⟨x, rfl⟩
  · rintro ⟨t, ht⟩
    obtain ⟨rfl, rfl⟩ := (show f t = y ∧ t = x from Prod.mk.inj ht)
    rfl


section Polynomial
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : E → F}

theorem polynomial_robust (hf : PMap f) :
    Finite (ConnectedComponents (robustLocus f)) ∧
    closure (f '' robustLocus f) = closure (range f) ∧
    (⋃ c, closure (f '' componentSet f c)) = closure (range f) :=
  ⟨robust_finite IsEmbedding.id (graph_id hf),
    dense_robust IsEmbedding.id (pmap_continuous hf) (graph_id hf),
    closed_cover IsEmbedding.id (pmap_continuous hf) (graph_id hf)⟩

end Polynomial

theorem circuit_cont (m : ℕ) (a : ℝ) : Continuous (finiteOutput m a) :=
  pmap_continuous (poly_output m a)

/-- P0 has finitely many actual robust components covering the
output closure, including all limits of escaping weights. -/
theorem raw_cover (m : ℕ) (a : ℝ) :
    (⋃ c, closure (finiteOutput m a '' componentSet (finiteOutput m a) c)) =
      closure (range (finiteOutput m a)) :=
  (polynomial_robust (poly_output m a)).2.2

theorem raw_finite (m : ℕ) (a : ℝ) :
    Finite (ConnectedComponents (robustLocus (finiteOutput m a))) :=
  (polynomial_robust (poly_output m a)).1

theorem raw_dense (m : ℕ) (a : ℝ) :
    closure (output m a '' robustLocus (output m a)) = closure (range (output m a)) := by
  rw [robust_agrees, output_comp, image_comp, range_comp,
    (embed_ambient m a).closure_image_eq, (embed_ambient m a).closure_image_eq,
    (polynomial_robust (poly_output m a)).2.1]

theorem raw_stable_dense (m : ℕ) (a : ℝ) :
    closure (output m a '' stableCore (output m a)) = closure (range (output m a)) :=
  dense_stableCore_of_dense_robustLocus _ (raw_dense m a)

theorem raw_stable_nonempty (m : ℕ) (a : ℝ) :
    Nonempty (ConnectedComponents (stableCore (output m a))) := by
  have hn := (range_nonempty (output m a)).closure
  rw [← raw_stable_dense] at hn
  obtain ⟨p, hp⟩ := image_nonempty.mp hn.of_closure
  exact ⟨ConnectedComponents.mk ⟨p, hp⟩⟩

end SignCompetition
