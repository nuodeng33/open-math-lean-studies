module

public import WitnessRows.Light

@[expose] public section
namespace MultiplicationBudget.WitnessRows
open Finset
noncomputable section

open scoped Pointwise
variable {A D C : Finset ℤ} {x y d : ℤ} {M R N : ℕ}

def light (A D : Finset ℤ) (R : ℕ) (x : ℤ) :=
  if (row A D x).card ≤ R then row A D x else ∅

def nextTo (A D : Finset ℤ) (R : ℕ) (a d : ℤ) :=
  light A D R (a+d) ∪ -light A (-D) R (a-d)

def avoid (A D : Finset ℤ) (R : ℕ) (u : ℤ × ℤ) (d : ℤ) :=
  nextTo A D R u.1 d ∪ nextTo A D R u.2 d

def touches (u v : ℤ × ℤ) := u.1=v.1 ∨ u.1=v.2 ∨ u.2=v.1 ∨ u.2=v.2

lemma light_card (A D : Finset ℤ) (R : ℕ) (x : ℤ) : (light A D R x).card ≤ R := by
  unfold light
  split
  · assumption
  simp

lemma next_card (A D : Finset ℤ) (R : ℕ) (a d : ℤ) : (nextTo A D R a d).card ≤ 2*R := by
  unfold nextTo
  apply (card_union_le ..).trans
  rw [card_neg,two_mul]
  exact Nat.add_le_add (light_card ..) (light_card ..)

lemma avoid_card (A D : Finset ℤ) (R : ℕ) (u : ℤ × ℤ) (d : ℤ) :
    (avoid A D R u d).card ≤ 4*R := by
  unfold avoid
  exact (card_union_le ..).trans ((Nat.add_le_add (next_card ..) (next_card ..)).trans
    (by omega))

variable {w : Quad} {u : ℤ × ℤ}

lemma adjacent (h : w ∈ witnesses A D R) :
    w.2.2 ∈ nextTo A D R w.1.1 w.2.1 ∧ w.2.2 ∈ nextTo A D R w.1.2 w.2.1 ∧
    w.2.1 ∈ nextTo A D R w.1.1 w.2.2 ∧ w.2.1 ∈ nextTo A D R w.1.2 w.2.2 := by
  obtain ⟨mem,_,lo,hi⟩ := mem_filter.mp h
  obtain ⟨ha,hb,hd,he,eq⟩ := quad_mem.mp mem
  have cross : w.1.2-w.2.1 = w.1.1-w.2.2 := by omega
  unfold total at lo
  unfold crossed at hi
  refine ⟨mem_union_left _ ?_,mem_union_right _ ?_,mem_union_right _ ?_,mem_union_left _ ?_⟩
  · rw [light,ite_eq_left lo]
    exact row_mem.mpr ⟨he,by rw [eq,add_sub_cancel_right];exact hb⟩
  · rw [cross,light,ite_eq_left hi]
    exact mem_neg.mpr ⟨-w.2.2,row_mem.mpr ⟨mem_neg.mpr ⟨_,he,rfl⟩,
      by rw [sub_neg_eq_add,sub_add_cancel];exact ha⟩,neg_neg _⟩
  · rw [light,ite_eq_left hi]
    exact mem_neg.mpr ⟨-w.2.1,row_mem.mpr ⟨mem_neg.mpr ⟨_,hd,rfl⟩,
      by rw [←cross,sub_neg_eq_add,sub_add_cancel];exact hb⟩,neg_neg _⟩
  rw [←eq,light,ite_eq_left lo]
  exact row_mem.mpr ⟨hd,by rw [add_sub_cancel_right];exact ha⟩

theorem forbidden (h : w ∈ witnesses A D R) (hits : touches u w.1) :
    w.2.2 ∈ avoid A D R u w.2.1 ∧ w.2.1 ∈ avoid A D R u w.2.2 := by
  obtain ⟨a,b,c,d⟩ := adjacent h
  simp only [avoid,mem_union]
  rcases hits with eq|eq|eq|eq <;> rw [eq] <;> tauto

end
end MultiplicationBudget.WitnessRows
