module

public import StructureCompetition.IntrinsicExamples.Components

/-! INTRINSIC §2. A semialgebraic model preserving exactly the coproduct topology. -/
@[expose] public section
namespace StructureCompetition.IntrinsicExamples
open Set Filter Topology RealProjection
open scoped Classical
noncomputable section

def place : TwoSheets → ℝ × ℝ :=
  Sum.elim (fun a => (a.val,0)) (fun b => (b.val,1))

theorem place_embedding : Topology.IsEmbedding place := by
  let f := fun a : LeftHalf => (a.val,(0:ℝ))
  let g := fun b : RightHalf => (b.val,(1:ℝ))
  have hf : Topology.IsEmbedding f := (isEmbedding_prodMkLeft (0:ℝ)).comp Topology.IsEmbedding.subtypeVal
  have hg : Topology.IsEmbedding g := (isEmbedding_prodMkLeft (1:ℝ)).comp Topology.IsEmbedding.subtypeVal
  have left : closure (range f) ⊆ {z | z.2 = 0} :=
    closure_minimal (by rintro _ ⟨_,rfl⟩;rfl) (isClosed_eq continuous_snd continuous_const)
  have right : closure (range g) ⊆ {z | z.2 = 1} :=
    closure_minimal (by rintro _ ⟨_,rfl⟩;rfl) (isClosed_eq continuous_snd continuous_const)
  have sep : Disjoint (closure (range f)) (closure (range g)) :=
    disjoint_left.mpr fun _ ha hb => zero_ne_one (Eq.trans (Eq.symm (left ha)) (right hb))
  exact hf.sumElim hg (sep.mono_right subset_closure) (sep.mono_left subset_closure)

theorem place_range (z : ℝ × ℝ) :
    z ∈ range place ↔ z.1 < 1/2 ∧ z.2 = 0 ∨ -1/2 < z.1 ∧ z.2 = 1 := by
  constructor
  · rintro ⟨a|b,rfl⟩
    · exact Or.inl ⟨a.property,rfl⟩
    exact Or.inr ⟨b.property,rfl⟩
  rcases z with ⟨x,y⟩
  rintro (⟨h,e⟩|⟨h,e⟩)
  · exact ⟨Sum.inl ⟨x,h⟩,Prod.ext rfl e.symm⟩
  exact ⟨Sum.inr ⟨x,h⟩,Prod.ext rfl e.symm⟩

theorem place_semi : Semi (fun z => z ∈ range place) := by
  have x : IsPoly (fun z : ℝ × ℝ => z.1) := PMap.fst.scalar
  have y : IsPoly (fun z : ℝ × ℝ => z.2) := PMap.snd.scalar
  exact (((x.lt (.const (1/2))).and (y.eq (.const 0))).or
    (((IsPoly.const (-1/2)).lt x).and (y.eq (.const 1)))).congr fun z => (place_range z).symm

theorem forget_graph :
    Semi (fun z : (ℝ × ℝ) × ℝ => ∃ x : TwoSheets, place x = z.1 ∧ forget x = z.2) := by
  have x : IsPoly (fun z : (ℝ × ℝ) × ℝ => z.1.1) := (PMap.fst.comp PMap.fst).scalar
  apply ((place_semi.preimage PMap.fst).and (x.eq PMap.snd.scalar)).congr
  have id (w : TwoSheets) : (place w).1 = forget w := by cases w <;> rfl
  intro z
  constructor
  · rintro ⟨⟨w,hw⟩,he⟩
    exact ⟨w,hw,(id w).symm.trans ((congrArg Prod.fst hw).trans he)⟩
  rintro ⟨w,hw,he⟩
  exact ⟨⟨w,hw⟩,(congrArg Prod.fst hw).symm.trans ((id w).trans he)⟩

end
end StructureCompetition.IntrinsicExamples
