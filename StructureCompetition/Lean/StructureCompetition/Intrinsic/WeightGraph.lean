module

public import StructureCompetition.Intrinsic.MarkedMotion

/-! The normalized coordinates are specified by polynomial equations with a common denominator. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Marked
open RealProjection SemiGeometry Metric
open scoped Classical
variable {V : Type} [Fintype V] [PartialOrder V]
  {x y : V → ℝ} {K : Set (V → ℝ)} {D : Set V}

omit [PartialOrder V] [Fintype V] in
lemma weight_poly (D : Set V) (i : V) :
    IsPoly (fun z : ℝ × (V → ℝ) => weight D z.1 z.2 i) := by
  have hx : IsPoly (fun z : ℝ × (V → ℝ) => z.2 i) := ((PMap.proj i).comp PMap.snd).scalar
  by_cases hi : i ∈ D
  · simpa only [weight,ite_eq_left hi] using hx
  simpa only [weight,ite_eq_right hi] using
    ((IsPoly.const 1).sub (PMap.fst (E := ℝ) (F := V → ℝ)).scalar).mul hx

omit [PartialOrder V] in
lemma mass_poly (D : Set V) :
    IsPoly (fun z : ℝ × (V → ℝ) => mass D z.1 z.2) :=
  (PMap.sum Finset.univ (z := fun i (z : ℝ × (V → ℝ)) => weight D z.1 z.2 i)
    (fun i _ => (weight_poly D i).as_map)).scalar

omit [PartialOrder V] in
lemma motion_relation (D : Set V) :
    Semi (fun z : (ℝ × (V → ℝ)) × (V → ℝ) =>
      ∀ i, weight D z.1.1 z.1.2 i = z.2 i * mass D z.1.1 z.1.2) := by
  let W := (ℝ × (V → ℝ)) × (V → ℝ)
  have h : PMap (fun z : W => z.2) := PMap.snd
  exact Semi.all_finite (p := fun i (z : W) =>
    weight D z.1.1 z.1.2 i = z.2 i * mass D z.1.1 z.1.2)
    fun i => ((weight_poly D i).comp PMap.fst).eq
      (((PMap.proj i).comp h).scalar.mul ((mass_poly D).comp PMap.fst))

end Marked

end
end StructureCompetition.Intrinsic
