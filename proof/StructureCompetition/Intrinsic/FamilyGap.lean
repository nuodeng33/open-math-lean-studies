module

public import StructureCompetition.Intrinsic.DistanceGap
public import StructureCompetition.Intrinsic.FamilyDistances

/-! A joint power gap for arbitrary semialgebraic families of distance vectors. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace PowerEstimate
open RealProjection SemiGeometry Module Metric
variable {n : ℕ} {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem semi_distances (b : Balls Y) (S : E → Fin n → Set Y)
    (h : ∀ i, Semi (fun z : E × Y => z.2 ∈ S z.1 i)) :
    Semi (fun z : E × Chain n => z.2 ∈ range (distances (S z.1))) := by
  let A := (E × Chain n) × Y
  have hp : PMap (fun z : A => z.1.1) := PMap.fst.comp PMap.fst
  have hx : PMap (fun z : A => z.2) := PMap.snd
  have hd : PMap (fun z : A => z.1.2) := PMap.snd.comp PMap.fst
  have all : Semi (fun z : A => ∀ i, z.1.2 i = infDist z.2 (S z.1.1 i)) :=
    Semi.all_finite (p := fun (i : Fin n) (z : A) => z.1.2 i = infDist z.2 (S z.1.1 i))
      (fun i => b.family_graph (S := fun p => S p i) (h i) hp hx ((PMap.proj i).comp hd).scalar)
  refine all.exists_vector.congr ?_
  intro z
  exact ⟨fun ⟨y,hy⟩ => ⟨y,(funext hy).symm⟩,
    fun ⟨y,hy⟩ => ⟨y,fun i => (congrFun hy i).symm⟩⟩

variable [FiniteDimensional ℝ E]

theorem family_gap (b : Balls Y) (S : E → Fin (n+1) → Set Y) (hn : finrank ℝ Y ≤ n)
    (h : ∀ i, Semi (fun z : E × Y => z.2 ∈ S z.1 i)) :
    ∃ B : ℕ, 0 < B ∧ ∀ p : E, ∃ δ > (0:ℝ), ∀ y : Y, infDist y (S p 0) < δ →
      (∀ i, 0 < infDist y (S p i)) →
        ∃ i : Fin n, infDist y (S p i.castSucc)^B < infDist y (S p i.succ) :=
  distance_gap S hn (semi_distances b S h)

end PowerEstimate

end
end StructureCompetition.Intrinsic
