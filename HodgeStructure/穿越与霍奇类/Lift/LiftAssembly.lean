import LiftWeights

namespace SharedLift
open Finset
noncomputable section
variable {S H V : Type*} [AddCommMonoid V]

/-- A state has a finite set of labels.  No closure requirement is imposed on
equal labels, and no closure under weighted averages is assumed. -/
structure Assembly (S H V : Type*) [AddCommMonoid V] where
  valid : S → Prop
  mark : S → Finset H
  read : S → V
  zero : ∃ a, valid a ∧ mark a = ∅ ∧ read a = 0
  join : ∀ a b, valid a → valid b → Disjoint (mark a) (mark b) →
    ∃ z, valid z ∧ (∀ i ∈ mark z, i ∈ mark a ∨ i ∈ mark b) ∧ read z = read a + read b

def FreeAt (C : Assembly S H V) (x : V) : Prop :=
  ∀ L : Finset H, ∃ p, C.valid p ∧ Disjoint (C.mark p) L ∧ C.read p = x

/-- A fixed positive integer scale, independent of the excluded labels. -/
def Supply (C : Assembly S H V) (x : V) : Prop :=
  ∃ m : ℕ, 0 < m ∧ FreeAt C (m • x)

variable {C : Assembly S H V}

theorem freeZero (C : Assembly S H V) : FreeAt C 0 := by
  obtain ⟨a,ha,hm,ho⟩ := C.zero
  intro L
  exact ⟨a,ha,by rw [hm]; simp,ho⟩

theorem freeAdd {x y : V} (hx : FreeAt C x) (hy : FreeAt C y) :
    FreeAt C (x+y) := by
  classical
  intro L
  obtain ⟨a,ha,hm,hr⟩ := hx L
  obtain ⟨b,hb,hn,hq⟩ := hy (L ∪ C.mark a)
  rw [disjoint_union_right] at hn
  obtain ⟨z,hz,hcontain,hval⟩ := C.join a b ha hb hn.2.symm
  refine ⟨z,hz,disjoint_left.mpr ?_,hval.trans (by rw [hr,hq])⟩
  intro i hi
  rcases hcontain i hi with h|h
  · exact disjoint_left.mp hm h
  · exact disjoint_left.mp hn.1 h

theorem freeN {x : V} (hx : FreeAt C x) (n : ℕ) : FreeAt C (n • x) := by
  induction n with
  | zero => simpa only [zero_smul] using freeZero C
  | succ n ih =>
    rw [succ_nsmul]
    exact freeAdd ih hx

theorem supplyAdd {x y : V} (hx : Supply C x) (hy : Supply C y) :
    Supply C (x+y) := by
  obtain ⟨m,hp,hm⟩ := hx
  obtain ⟨n,hq,hn⟩ := hy
  refine ⟨m*n,Nat.mul_pos hp hq,?_⟩
  rw [smul_add]
  apply freeAdd
  · rw [Nat.mul_comm, mul_smul]
    exact freeN hm n
  · rw [mul_smul]
    exact freeN hn m

theorem supplySum {ι : Type*} (s : Finset ι) (z : ι → V)
    (h : ∀ i ∈ s, Supply C (z i)) : Supply C (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,one_pos,?_⟩
    simp only [Finset.sum_empty,smul_zero]
    exact freeZero C
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact supplyAdd (h a (mem_insert_self _ _)) (ih fun i hi =>
      h i (mem_insert_of_mem hi))

end
end SharedLift
