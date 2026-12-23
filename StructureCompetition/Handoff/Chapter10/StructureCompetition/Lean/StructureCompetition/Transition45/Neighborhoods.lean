module

public import StructureCompetition.Transition45.Types

/-! Simultaneous local counts in pairwise disjoint open neighborhoods of finitely many centers. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P X Y I : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Zero Y] {p : P} {x : X}
    {F : P × X → Y} {G : Set (P × X)} {U : Set X}
    {b : I → P → X} {V : P → I → Prop} {R : P → Prop}
variable {J : I → Type*} {y : I → X} {u : I → Set X}
    {s : ∀ i, J i → P → X} {vis : ∀ i, P → J i → Prop} {off : I → P → Prop}

theorem Packet.disjoint [Finite I] [∀ i, Finite (J i)] (inj : Function.Injective y)
    (res : ∀ i, Packet F G p (y i) (s i) (vis i) (off i)) (sub : ∀ i, u i ∈ 𝓝 (y i)) :
    ∃ A : I → Set X, (∀ i, IsOpen (A i) ∧ y i ∈ A i ∧ A i ⊆ u i) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      ∀ i, Local F G p (A i) (s i) (vis i) (off i) := by
  obtain ⟨D,localD,sep⟩ := (finite_range y).t2_separation
  choose A incl op ctr ok using fun i =>
    (res i).localize (inter_mem (sub i) ((localD (y i)).2.mem_nhds (localD _).1))
  refine ⟨A,fun i => ⟨op i,ctr i,fun _ h => (incl i h).1⟩,?_,ok⟩
  intro i j ne
  exact (sep (mem_range_self i) (mem_range_self j) (inj.ne ne)).mono
    (fun _ h => (incl i h).2) (fun _ h => (incl j h).2)

def label (s : ∀ i, J i → P → X) (j : Sigma J) := s j.1 j.2
def visible (vis : ∀ i, P → J i → Prop) (q : P) (j : Sigma J) := vis j.1 q j.2
def regularRegion (off : I → P → Prop) (q : P) := ∀ i, off i q

omit [NormedAddCommGroup P] [NormedAddCommGroup X] [NormedSpace ℝ P] [NormedSpace ℝ X] in
theorem fiber_union (u : I → Set X) :
    validFiber (⋃ i, u i) F G p = ⋃ i, validFiber (u i) F G p := by
  ext a
  simp only [validFiber,mem_ofPred,mem_iUnion,exists_and_right]

end
end StructureCompetition.Transition45
