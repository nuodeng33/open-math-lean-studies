module

public import StructureCompetition.Intrinsic.SignPresentation
public import StructureCompetition.Intrinsic.PositiveImage
public import StructureCompetition.SemiGeometry.Images

/-! Semialgebraicity of the entire height region in ordinary real coordinates. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

open RealProjection SemiGeometry
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type} {c : HeightRule E ι}

lemma Scalar.pre {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] {f : E → ℝ} {u : D → E} (hf : Scalar f) (hu : PMap u) :
    Scalar (fun x => f (u x)) :=
  ⟨hf.cont.comp (pmap_continuous hu),hf.graph.preimage ((hu.comp PMap.fst).prod PMap.snd)⟩

def levels (c : HeightRule E ι) (k : ℕ) :=
  {v : E × ℝ | v.2 ∈ Icc 0 1 ∧ ∀ i, v.2 * c.h i v.1 ^ k ≤ c.r i v.1}

theorem levels_semi [Finite ι] (hc : Definable c) (k : ℕ) :
    Semi (fun x => x ∈ levels c k) := by
  have hs : IsPoly (fun v : E × ℝ => v.2) := PMap.snd.scalar
  refine (((IsPoly.const 0).le hs).and (hs.le (IsPoly.const 1))).and ?_
  exact Semi.all_finite (p := fun i (v : E × ℝ) => v.2 * c.h i v.1 ^ k ≤ c.r i v.1)
    fun i => ((Scalar.polynomial hs).mul (((hc.2 i).pre PMap.fst).pow k)).le
      ((hc.1 i).pre PMap.fst)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem levels_domain [Finite ι] {k : ℕ} (hk : 0 < k) (x : E) :
    x ∈ c.domain ↔ ∃ s : ℝ, 0 < s ∧ (x,s) ∈ levels c k := by
  rw [← c.positive_image k hk]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,hz,z.val.2.property,z.property⟩
  rintro ⟨s,hp,hs,ok⟩
  exact ⟨⟨(x,⟨s,hs⟩),ok⟩,hp,rfl⟩

end
end StructureCompetition.Intrinsic
