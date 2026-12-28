module

public import StructureCompetition.Triangulation.WallTests
public import StructureCompetition.Triangulation.FiniteFaces

/-! Every face stays in the domain. Projection and height are polynomial maps. -/
@[expose] public section
namespace StructureCompetition.Triangulation
open Set Filter Topology RealProjection SemiGeometry Intrinsic.Marked
noncomputable section
open scoped Classical

namespace Prism

variable {V T : Type} [Fintype V] [Fintype T] {n : ℕ}

variable {K : Set (V → ℝ)}

lemma faces (h : Level V T n) (hk : Faces K) : Faces (domain h K) := by
  rintro z ⟨hn,hz,i,j,p,ij,c⟩ w hw sub
  exact ⟨hw,hk _ hz _ (base_normal hw) (base_mono hw hn sub),i,j,p,ij,
    fun v t hp => c v t (sub (a := (v,t)) hp)⟩

lemma compact (h : Level V T n) (hk : Faces K) : IsCompact (domain h K) :=
  compact_faces (fun _ hz => hz.1) (faces h hk)

lemma definable (h : Level V T n) (hk : Faces K) : Semi (fun z => z ∈ domain h K) :=
  semi_faces (fun _ hz => hz.1) (faces h hk)

def sumLift : (V × T → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun := base
  map_add' := by intro x y;ext v;simp [base,Finset.sum_add_distrib]
  map_smul' := by intro c x;ext v;simp [base,Finset.mul_sum]

omit [Fintype V] in
lemma base_poly : PMap (base : (V × T → ℝ) → V → ℝ) :=
  PMap.linear sumLift

lemma base_cont : Continuous (base : (V × T → ℝ) → V → ℝ) :=
  sumLift.continuous_of_finiteDimensional

lemma weight_poly (a : V → ℝ) : IsPoly (weight a) :=
  IsPoly.sum Finset.univ (z := fun i (x : V → ℝ) => x i * a i)
    fun i _ => (PMap.proj i).scalar.mul (.const _)

lemma total_poly (h : Level V T n) : IsPoly (total h) :=
  weight_poly _

omit [Fintype T] in
lemma walls (h : Level V T n) (hd : Semi (fun x => x ∈ K)) (hs : ∀ x ∈ K, normalized x) :
    Walls K (floorAt h) where
  continuous i := (poly_continuous (weight_poly (level h i))).continuousOn
  graph i := (hd.preimage PMap.fst).and
    (((weight_poly (level h i)).comp PMap.fst).eq PMap.snd.scalar)
  ordered x hx _ _ ij := weighted_le (hs x hx).1 fun v _ => h.ordered v ij

end Prism

end
end StructureCompetition.Triangulation
