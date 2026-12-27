module

public import StructureCompetition.Transition45.Neighborhoods

/-! Combine local branches as a dependent finite union without losing their visibility tests. -/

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

theorem Local.union [Finite I]
    (hs : ∀ i, Local F G p (u i) (s i) (vis i) (off i))
    (hd : ∀ i j, i ≠ j → Disjoint (u i) (u j)) :
    Local F G p (⋃ i, u i) (label s) (visible vis) (regularRegion off) := by
  have valid := eventually_all.mpr fun i => (hs i).sound
  constructor
  · filter_upwards [valid] with q h
    rintro ⟨i,j⟩ hj
    rw [fiber_union]
    exact mem_iUnion.mpr ⟨i,h i j hj⟩
  · filter_upwards [valid,eventually_all.mpr fun i => (hs i).unique] with q h uniq
    rintro ⟨i,j⟩ ⟨k,l⟩ hj hl eq
    have id : i = k := by
      by_contra ne
      have hi := (h i j hj).1
      have hk := (h k l hl).1
      change s i j q = s k l q at eq
      exact Set.disjoint_left.mp (hd i k ne) (eq ▸ hi) hk
    subst k
    rw [uniq i j l hj hl eq]
  · filter_upwards [eventually_all.mpr fun i => (hs i).analytic] with q h
    exact fun j => h _ j.2
  filter_upwards [eventually_all.mpr fun i => (hs i).complete] with q h
  intro good a ha
  rw [fiber_union] at ha
  obtain ⟨i,hi⟩ := mem_iUnion.mp ha
  obtain ⟨j,hj,eq⟩ := h i (good i) a hi
  exact ⟨⟨i,j⟩,hj,eq⟩

theorem Packet.simultaneous [Finite I] [∀ i, Finite (J i)] (inj : Function.Injective y)
    (res : ∀ i, Packet F G p (y i) (s i) (vis i) (off i)) (sub : ∀ i, u i ∈ 𝓝 (y i)) :
    ∃ A : I → Set X, (∀ i, IsOpen (A i) ∧ y i ∈ A i ∧ A i ⊆ u i) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      Local F G p (⋃ i, A i) (label s) (visible vis) (regularRegion off) := by
  obtain ⟨D,op,sep,reg⟩ := Packet.disjoint inj res sub
  exact ⟨D,op,sep,Local.union reg sep⟩

end
end StructureCompetition.Transition45
