module

public import StructureCompetition.Intrinsic.Region

/-! All three regions have semialgebraic coordinate images under a definable height rule. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Geometric
open RealProjection SemiGeometry
variable {P E : Type} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type} {c : HeightRule P ι} {k : ℕ} {e : P → E} {M R : Set P} {A : Set (c.space k)}

variable [FiniteDimensional ℝ E] [Finite ι]

lemma region_of_rule {r : HeightRule E ι} (he : IsEmbedding e) (h : Definable r)
    (eq : c = restrict r he.continuous)
    (hm : Semi (fun x => x ∈ e '' M)) (hr : Semi (fun x => x ∈ e '' R))
    (crit : ∀ z, z ∈ A ↔ c.project k z ∈ M ∧ (0 < c.height k z ∨ c.project k z ∈ R)) :
    Region e c k M R A := by
  refine ⟨he,?_,?_,crit⟩
  · exact hm.congr fun _ =>
      ⟨fun ⟨x,hx,h⟩ => ⟨⟨x,hx⟩,h⟩,fun ⟨x,h⟩ => ⟨_,x.property,h⟩⟩
  have hp : PMap (fun z : E × ℝ => z.1) := PMap.fst
  have ht : IsPoly (fun z : E × ℝ => z.2) := PMap.snd.scalar
  refine ((levels_semi h k).and
    ((hm.preimage hp).and (ht.positive.or (hr.preimage hp)))).congr ?_
  subst c
  rintro ⟨x,s⟩
  constructor
  · rintro ⟨⟨hs,hq⟩,⟨y,hy,rfl⟩,hor⟩
    let v : (restrict r he.continuous).space k := ⟨(y,⟨s,hs⟩),hq⟩
    have hv : v ∈ A := by
      refine (crit v).mpr ⟨hy,?_⟩
      rcases hor with pos|⟨z,hz,hzy⟩
      · exact Or.inl pos
      exact Or.inr (show y ∈ R from he.injective hzy ▸ hz)
    exact ⟨⟨v,hv⟩,rfl⟩
  rintro ⟨z,heq⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
  obtain ⟨hm',hh⟩ := (crit _).mp z.property
  exact ⟨⟨z.val.val.2.property,z.val.property⟩,⟨_,hm',rfl⟩,
    hh.imp_right fun hv => ⟨_,hv,rfl⟩⟩

end Geometric

end
end StructureCompetition.Intrinsic
