module

public import StructureCompetition.Intrinsic.MotionJoin

/-! Uniform coordinates on the positive layer, robust locus and stable core. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Geometric
open RealProjection SemiGeometry
variable {P E : Type} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type} {c : HeightRule P ι} {k : ℕ} {e : P → E} {M R : Set P} {A : Set (c.space k)}

def downstairs (e : P → E) (M : Set P) (x : M) := e x.val
def upstairs (e : P → E) (c : HeightRule P ι) (k : ℕ) (A : Set (c.space k)) (z : A) :=
  (e (c.project k z.val),c.height k z.val)

structure Region (e : P → E) (c : HeightRule P ι) (k : ℕ)
    (M R : Set P) (A : Set (c.space k)) : Prop where
  embed : IsEmbedding e
  lower : Semi (fun x => x ∈ range (downstairs e M))
  upper : Semi (fun z => z ∈ range (upstairs e c k A))
  criterion : ∀ z, z ∈ A ↔ c.project k z ∈ M ∧
    (0 < c.height k z ∨ c.project k z ∈ R)

namespace Region

variable (w : Region e c k M R A)

include w

def project (w : Region e c k M R A) (z : A) : M := ⟨c.project k z.val,((w.criterion _).mp z.property).1⟩

lemma continuous_project : Continuous w.project :=
  ((c.continuous_project k).comp continuous_subtypeVal).subtype_mk _

lemma down_embedding : IsEmbedding (downstairs e M) := w.embed.comp IsEmbedding.subtypeVal

lemma up_embedding : IsEmbedding (upstairs e c k A) :=
  ((w.embed.prodMap (IsEmbedding.subtypeVal (p := fun x : ℝ => x ∈ I))).comp
    IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal

lemma projection [FiniteDimensional ℝ E] :
    Trace (upstairs e c k A) (downstairs e M) w.project :=
  Trace.of_poly w.continuous_project w.upper PMap.fst (fun _ => rfl)

lemma ext {z u : A} (he : w.project z = w.project u)
    (hh : c.height k z.val = c.height k u.val) : z = u :=
  w.up_embedding.injective (Prod.ext (congrArg (downstairs e M) he) hh)

end Region

end Geometric

end
end StructureCompetition.Intrinsic
