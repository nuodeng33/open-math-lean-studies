module

public import StructureCompetition.ProjectionAxis.Faces

/-! Apply the induction hypothesis to the compact base and to the bounded parts of the tests.
Restrict the resulting complex itself, so no extra material projects outside the base. -/
@[expose] public section
namespace StructureCompetition.ProjectionAxis
open Set Filter Topology RealProjection SemiGeometry Intrinsic.Marked Triangulation
open scoped Classical
noncomputable section

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {D : I → Set (E × ℝ)} {n : ℕ}

variable [FiniteDimensional ℝ E]

theorem base_flags (b : Bands D n) (hc : CanMark E) :
    ∃ (V : Type) (_ : Fintype V) (_ : PartialOrder V), Nonempty (BaseFlags b V) := by
  let A : Option (↥b.tests) → Set E
    | none => b.base
    | some t => b.base ∩ t.val
  have bounded (a) : Bornology.IsBounded (A a) := by
    cases a with
    | none => exact b.compact.isBounded
    | some t => exact b.compact.isBounded.subset inter_subset_left
  have semi (a) : Semi (fun x => x ∈ A a) := by
    cases a with
    | none => exact b.definable
    | some t => exact b.definable.and (b.test_semi t.val t.property)
  obtain ⟨V,fv,pv,⟨r⟩⟩ := hc A bounded semi
  let K := r.K ∩ r.g ⁻¹' b.base
  have sub : K ⊆ r.K := inter_subset_left
  have closed : IsClosed K :=
    r.continuous.preimage_isClosed_of_isClosed r.compact.isClosed b.compact.isClosed
  have cut : Semi (fun x => x ∈ K) := by
    apply (r.graph.and (b.definable.preimage PMap.snd)).exists_vector.congr
    intro x
    change (∃ y, (x ∈ r.K ∧ r.g x = y) ∧ y ∈ b.base) ↔ (x ∈ r.K ∧ r.g x ∈ b.base)
    exact ⟨fun ⟨y,⟨hx,e⟩,hy⟩ => ⟨hx,e.symm ▸ hy⟩,fun h => ⟨_,⟨h.1,rfl⟩,h.2⟩⟩
  refine ⟨V,fv,pv,⟨{
    K := K
    compact := r.compact.of_isClosed_subset closed sub
    definable := cut
    simplex := fun x hx => r.simplex x (sub hx)
    faces := ?_
    g := r.g
    continuous := r.continuous.mono sub
    graph := ?_
    inj := r.inj.mono sub
    chain := fun x hx => r.chain x (sub hx)
    greatest := fun x hx => r.greatest x (sub hx)
    image := ?_
    marks := ?_
  }⟩⟩
  · intro x hx y hy le
    refine close_face closed (r.simplex x hx.1) hy le ?_
    intro z hz eq
    have zk := r.faces x hx.1 z hz eq.subset
    exact ⟨zk,(r.same x hx.1 z zk eq.symm none).mp hx.2⟩
  · apply ((cut.preimage PMap.fst).and r.graph).congr
    intro z
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,sub h.1,h.2⟩⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact hx.2
    intro y hy
    obtain ⟨x,hx,rfl⟩ := r.cover none hy
    exact ⟨x,⟨hx,hy⟩,rfl⟩
  intro x hx y hy i gx gy t ht
  have eq : r.g x ∈ b.base ∩ t ↔ r.g y ∈ b.base ∩ t :=
    r.marked x hx.1 y hy.1 i gx gy (some ⟨t,ht⟩)
  exact ⟨fun h => (eq.mp ⟨hx.2,h⟩).2,fun h => (eq.mpr ⟨hy.2,h⟩).2⟩

end
end StructureCompetition.ProjectionAxis
