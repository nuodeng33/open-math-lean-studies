module

public import CutRanks.Shifts

@[expose] public section
namespace MultiplicationBudget.CutRanks
open Polynomial
noncomputable section

open ReverseBounds

def Apart (r : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a < b → a+r < b

variable {K : Type} [Field K] {V U E : Space K} {D A : Finset ℕ}
  {k l r c n m b : ℕ}

lemma independent_of_gaps (x : Fin n → K[X]) (nz : ∀ i, x i ≠ 0)
    (far : ∀ i j, i ≠ j → (x i).natDegree+r < (x j).natDegree ∨
      (x j).natDegree+r < (x i).natDegree) : Independent r x := by
  classical
  intro u low eq i
  by_contra ne
  let s := Finset.univ.filter fun j => u j ≠ 0
  let p := fun j => x j * u j
  obtain ⟨j,hj,high⟩ := Finset.exists_max_image s (fun j => (p j).natDegree)
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩⟩
  have jn := (Finset.mem_filter.mp hj).2
  have hn := mul_ne_zero (nz j) jn
  have ej : (p j).natDegree = (x j).natDegree+(u j).natDegree :=
    natDegree_mul (nz j) jn
  have hz := congrArg (fun q : K[X] => q.coeff (p j).natDegree) eq
  change (∑ i, p i).coeff (p j).natDegree = (0:K[X]).coeff _ at hz
  rw [finsetSum_coeff,Finset.sum_eq_single j,coeff_natDegree,coeff_zero] at hz
  · exact leadingCoeff_ne_zero.mpr hn hz
  · intro a _ ha
    by_cases an : u a = 0
    · simp [p,an]
    have le := high a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,an⟩)
    have ea : (p a).natDegree = (x a).natDegree+(u a).natDegree :=
      natDegree_mul (nz a) an
    have := low a
    have := low j
    apply coeff_eq_zero_of_natDegree_lt
    rcases far a j ha with h|h <;> omega
  simp

lemma Cut.apart (cut : Cut k l r c V U E) (piv : Pivots V D)
    (sub : A ⊆ D) (sep : Apart r A) :
    (2*l+1)*A.card + 2*(r+c) ≤ 2*totalCost (k+l)+(2*l+1) := by
  let f := A.equivFin.symm
  have h (i : Fin A.card) := (piv _).mp (sub (f i).property)
  choose x hx nz deg using h
  apply cut.independence (independent_of_gaps x nz ?_) hx
  intro i j ne
  rw [deg,deg]
  have dif : (f i).val ≠ (f j).val := fun e => ne (f.injective (Subtype.ext e))
  rcases lt_or_gt_of_ne dif with lt|gt
  · exact Or.inl (sep _ (f i).property _ (f j).property lt)
  exact Or.inr (sep _ (f j).property _ (f i).property gt)

theorem net (D : Finset ℕ) (r : ℕ) :
    ∃ A ⊆ D, Apart r A ∧ ∀ x ∈ D, ∃ y ∈ A, x ≤ y+r ∧ y ≤ x+r := by
  classical
  let S := D.powerset.filter (Apart r)
  have start : ∅ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
    by simp [Apart]⟩
  obtain ⟨A,hA,maximal⟩ := Finset.exists_max_image S Finset.card ⟨∅,start⟩
  obtain ⟨sub,sep⟩ := Finset.mem_filter.mp hA
  rw [Finset.mem_powerset] at sub
  refine ⟨A,sub,sep,?_⟩
  intro x hx
  by_contra! bad
  have fresh : x ∉ A := fun h => (bad _ h (by omega)).not_ge (by omega)
  have h : Apart r (insert x A) := by
    intro i hi j hj lt
    rcases Finset.mem_insert.mp hi with rfl|h₁ <;>
      rcases Finset.mem_insert.mp hj with rfl|h₂
    · omega
    · exact bad j h₂ (by omega)
    · by_contra! small
      have := bad i h₁ small
      omega
    exact sep i h₁ j h₂ lt
  have bigger : insert x A ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx sub),h⟩
  have le := maximal _ bigger
  rw [Finset.card_insert_of_notMem fresh] at le
  omega

end
end MultiplicationBudget.CutRanks
