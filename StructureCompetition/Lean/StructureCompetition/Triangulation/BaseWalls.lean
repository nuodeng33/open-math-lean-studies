module

public import StructureCompetition.Triangulation.ConvexWeights
public import StructureCompetition.ProjectionAxis.FlagData
public import StructureCompetition.ProjectionBands.Stretch

/-! Finite labels record the values of the ordered walls at the vertices. -/
@[expose] public section
namespace StructureCompetition.Triangulation
open Set Filter Topology RealProjection SemiGeometry Intrinsic.Marked
noncomputable section
open scoped Classical

open ProjectionAxis ProjectionBands Prism

variable {E I V T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype V] [PartialOrder V] [Fintype T] {n : ℕ}
    {D : I → Set (E × ℝ)} {b : Bands D n}
    {r : BaseFlags b V} {h : Level V T n}

def agrees (r : BaseFlags b V) (h : Level V T n) :=
  ∀ (i : Fin (n+1)) (v : V), level h i v = b.wall i (r.g (vertex v))

lemma levels (r : BaseFlags b V) :
    ∃ (T : Type) (_ : Fintype T) (h : Level V T n), agrees r h := by
  let q : Fin (n+1) × V → ℝ := fun p => b.wall p.1 (r.g (vertex p.2))
  let T' := Set.range q
  let _ : Fintype T' := (Set.finite_range q).fintype
  let L : Level V T' n :=
    { key := fun i v => ⟨q (i,v),⟨(i,v),rfl⟩⟩
      value := Subtype.val
      faithful := Subtype.val_injective
      ordered := fun v => b.ordered (r.g (vertex v)) }
  exact ⟨T',inferInstance,L,fun _ _ => rfl⟩

def curved (r : BaseFlags b V) (i : Fin (n+1)) (x : V → ℝ) := b.wall i (r.g x)

variable [FiniteDimensional ℝ E]

lemma curved_walls (r : BaseFlags b V) : Walls r.K (curved r) := by
  refine ⟨fun i => (b.continuous i).comp_continuousOn r.continuous,?_,
    fun x _ => b.ordered (r.g x)⟩
  intro i
  have h₁ : PMap (fun z : ((V → ℝ) × ℝ) × E => (z.1.1,z.2)) :=
    (PMap.fst.comp PMap.fst).prod PMap.snd
  have h₂ : PMap (fun z : ((V → ℝ) × ℝ) × E => (z.2,z.1.2)) :=
    PMap.snd.prod (PMap.snd.comp PMap.fst)
  have ht : Semi (fun z : ((V → ℝ) × ℝ) × E =>
      (z.1.1 ∈ r.K ∧ r.g z.1.1 = z.2) ∧ b.wall i z.2 = z.1.2) :=
    (r.graph.preimage h₁).and ((b.graph i).preimage h₂)
  refine ht.exists_vector.congr ?_
  intro x
  simp [curved,and_assoc]

omit [FiniteDimensional ℝ E] in
lemma flags_agree (r : BaseFlags b V) {x y : V → ℝ}
    (hx : x ∈ r.K) (hy : y ∈ r.K) (e : support x = support y) :
    SameTests b.tests (r.g x) (r.g y) := by
  obtain ⟨i,hi⟩ := r.greatest _ hx
  exact r.marks x hx y hy i hi (by rwa [← e])

end
end StructureCompetition.Triangulation
