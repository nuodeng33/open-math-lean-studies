module

public import StructureCompetition.Intrinsic.OpenPresentation

/-! Finite orbit quotients are open and proper, covering the usual finite register symmetries. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Presentations
open RealProjection SemiGeometry Contact
variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] {q : Q → P}
  {X : Type} [PseudoMetricSpace X] {f : P → X}

theorem finite_quotient {ι : Type} [Finite ι]
    (F : ι → Q → Q) (hc : ∀ i, Continuous (F i))
    (orbit : ∀ x y, q x = q y ↔ ∃ i, F i x = y) (hq : IsQuotientMap q) :
    IsOpenMap q ∧ IsProperMap q := by
  have saturation (U : Set Q) : q ⁻¹' (q '' U) = ⋃ i, F i ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      obtain ⟨i,hi⟩ := (orbit x y).mp he.symm
      exact mem_iUnion.mpr ⟨i,show F i x ∈ U from hi.symm ▸ hy⟩
    intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact ⟨F i x,hi,((orbit _ _).mpr ⟨i,rfl⟩).symm⟩
  constructor
  · intro U hu
    rw [← hq.isCoinducing.isOpen_preimage,saturation]
    exact isOpen_iUnion fun i => hu.preimage (hc i)
  apply isProperMap_iff_isClosedMap_and_compact_fibers.mpr
  refine ⟨hq.continuous,?_,?_⟩
  · intro U hu
    rw [← hq.isCoinducing.isClosed_preimage,saturation]
    exact isClosed_iUnion_of_finite fun i => hu.preimage (hc i)
  intro p
  obtain ⟨x,rfl⟩ := hq.surjective p
  have sub : q ⁻¹' {q x} ⊆ range (fun i => F i x) :=
    fun y hy => (orbit x y).mp (show q y = q x from hy).symm
  exact ((Set.finite_range _).subset sub).isCompact

theorem identity_choice (q : Q ≃ₜ P) :
    Continuous q ∧ IsOpenMap q ∧ Function.Surjective q ∧ IsProperMap q :=
  ⟨q.continuous,q.isOpenMap,q.surjective,q.isProperMap⟩

lemma passive_factor (P Q : Type) [TopologicalSpace P] [TopologicalSpace Q] [ConnectedSpace Q] :
    Continuous (Prod.fst : P × Q → P) ∧ IsOpenMap (Prod.fst : P × Q → P) ∧
      Function.Surjective (Prod.fst : P × Q → P) ∧
      ∀ p, IsConnected ((Prod.fst : P × Q → P) ⁻¹' {p}) := by
  refine ⟨continuous_fst,isOpenMap_fst,fun p => ⟨(p,Classical.arbitrary Q),rfl⟩,fun p => ?_⟩
  have eq : (Prod.fst : P × Q → P) ⁻¹' {p} = range (fun x : Q => (p,x)) := by
    ext ⟨a,b⟩
    exact ⟨fun h => ⟨b,Prod.ext (show a = p from h).symm rfl⟩,
      fun ⟨_,e⟩ => (Prod.mk.inj e).1.symm⟩
  rw [eq]
  exact isConnected_range (continuous_const.prodMk continuous_id)

end Presentations

end
end StructureCompetition.Intrinsic
