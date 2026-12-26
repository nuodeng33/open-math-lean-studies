module

public import TensorFrontiers.Exact.Root

/-! Polynomial comparisons and finite Boolean combinations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition.RealProjection Polynomial Set Filter Topology
open scoped Polynomial Classical

namespace TensorFrontiers.Exact

namespace Test
variable {ι : Type*}
def eqZero (p : ZPoly ι) : Test ι :=
  ⟨{p}, fun x => atPoint x p = 0⟩

def leZero (p : ZPoly ι) : Test ι :=
  ⟨{p}, fun x => atPoint x p ≤ 0⟩

def pos (p : ZPoly ι) : Test ι :=
  ⟨{p}, fun x => 0 < atPoint x p⟩

def both (A B : Test ι) : Test ι :=
  ⟨A.guards ∪ B.guards, fun x => A.accepts x ∧ B.accepts x⟩

def implies (A B : Test ι) : Test ι :=
  ⟨A.guards ∪ B.guards, fun x => A.accepts x → B.accepts x⟩

def each {κ : Type*} [Fintype κ] (A : κ → Test ι) : Test ι :=
  ⟨Finset.univ.biUnion fun i => (A i).guards, fun x => ∀ i, (A i).accepts x⟩

theorem eqZero_sound (p : ZPoly ι) : (eqZero p).Sound :=
  fun _ _ h => (h _ (Finset.mem_singleton_self p)).zero

theorem leZero_sound (p : ZPoly ι) : (leZero p).Sound := by
  intro x y h
  exact not_lt.symm.trans ((not_congr (h p (Finset.mem_singleton_self p)).1).trans not_lt)

theorem pos_sound (p : ZPoly ι) : (pos p).Sound :=
  fun _ _ h => (h p (Finset.mem_singleton_self p)).1

theorem Sound.both {A B : Test ι} (ha : A.Sound) (hb : B.Sound) :
    (A.both B).Sound := fun x y h =>
  and_congr (ha x y (h.mono Finset.subset_union_left)) (hb x y (h.mono Finset.subset_union_right))

theorem Sound.implies {A B : Test ι} (ha : A.Sound) (hb : B.Sound) :
    (A.implies B).Sound := fun x y h =>
  imp_congr (ha x y (h.mono Finset.subset_union_left)) (hb x y (h.mono Finset.subset_union_right))

theorem each_sound {κ : Type*} [Fintype κ] {A : κ → Test ι} (ha : ∀ i, (A i).Sound) :
    (each A).Sound := fun x y h => forall_congr' fun i =>
  ha i x y (fun p hp => h p (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩))

end Test

def labels {κ ι : Type*} [Fintype κ] (f : κ → ι) : List ι :=
  Finset.univ.toList.map f

@[simp] theorem mem_labels {κ ι : Type*} [Fintype κ] (f : κ → ι) (i : ι) :
    i ∈ labels f ↔ ∃ j, f j = i := by simp [labels]

end TensorFrontiers.Exact
