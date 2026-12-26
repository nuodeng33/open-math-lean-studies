module

public import TensorFrontiers.TR10.Cubic.Normalize.Ordering

/-! An edge count suffices for the stress elimination inequality. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Normalize

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

variable {α : Type} [Fintype α] [DecidableEq α]
    {V : Submodule ℂ (α → ℂ)} {p : κ → α → ℂ}
    {S : Finset κ} {N : Finset α} {o : α → ℕ}

/-- Count directed entries including the diagonal. For a vertex star with
q neighbors the count is q+1+2(4q-6), with no missing pair adjoined. -/
def entryCount (p : κ → α → ℂ) (S : Finset κ) (N : Finset α) : ℕ :=
  ∑ i ∈ N, (N.filter (pairedOn p S i)).card

omit [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α] in
theorem paired_comm {i j : α} : pairedOn p S i j ↔ pairedOn p S j i := by
  constructor <;> rintro ⟨f,hf,hi,hj⟩ <;> exact ⟨f,hf,hj,hi⟩

omit [Fintype κ] [DecidableEq κ] in
theorem earlier_eq (h : Region p S N) (o : α → ℕ) (i : α) :
    lowerRow p S o i = earlier p S N o i := by
  ext j
  constructor
  · intro hj
    have hp := (mem_filter.mp hj).2
    obtain ⟨t, ht, _, hnj⟩ := hp.2
    exact mem_filter.mpr ⟨(h.cover j).mpr ⟨t,ht,hnj⟩, hp⟩
  exact fun hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩

omit [Fintype κ] [DecidableEq κ] in
theorem earlier_count (h : Region p S N) (hi : Set.InjOn o ↑N) :
    2 * (∑ i ∈ N, (earlier p S N o i).card) = entryCount p S N + N.card := by
  let f (i j : α) := if o j ≤ o i ∧ pairedOn p S i j then 1 else (0 : ℕ)
  have he (i : α) (hin : i ∈ N) (j : α) (hjn : j ∈ N) :
      f i j + f j i = (if pairedOn p S i j then 1 else 0) + (if i = j then 1 else 0) := by
    by_cases hji : i = j
    · subst j
      obtain ⟨t, ht, hx⟩ := (h.cover i).mp hin
      have hp : pairedOn p S i i := ⟨t, ht, hx, hx⟩
      simp [f, hp]
    have hn : o i ≠ o j := fun e => hji (hi hin hjn e)
    rw [show f j i = (if o i ≤ o j ∧ pairedOn p S i j then 1 else 0) by
      unfold f; simp only [paired_comm (i := j)]]
    unfold f
    split_ifs <;> first | omega | grind
  have hd : (∑ i ∈ N, (earlier p S N o i).card) = ∑ i ∈ N, ∑ j ∈ N, f i j := by
    simp only [earlier, Finset.card_filter, f]
  rw [hd, two_mul]
  calc
    _ = ∑ i ∈ N, ∑ j ∈ N, (f i j + f j i) := by
      simp only [Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_comm
    _ = ∑ i ∈ N, ((N.filter (pairedOn p S i)).card + 1) := by
      refine Finset.sum_congr rfl fun i hi' => ?_
      rw [Finset.sum_congr rfl (he i hi'), Finset.sum_add_distrib, Finset.card_filter]
      simp [hi']
    _ = _ := by simp [Finset.sum_add_distrib, entryCount]

omit [Fintype κ] [DecidableEq κ] in
theorem budget_of_count (h : Region p S N) (ht : Tetra p V)
    (he : entryCount p S N + 8 ≤ 2 * S.card + 5 * N.card) : Budget p S N := by
  obtain ⟨o, ho⟩ := good_order h ht
  refine ⟨o, ?_⟩
  simp_rw [earlier_eq h]
  have hc := earlier_count h ho.1
  have hl := (need_le N.card).trans (Nat.add_le_add_right ho.2 _)
  have heq : (∑ i ∈ N, ((earlier p S N o i).card - 3)) +
      (∑ i ∈ N, min 3 (earlier p S N o i).card) =
      ∑ i ∈ N, (earlier p S N o i).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by omega
  omega

end TensorFrontiers.TR10.Cubic.Normalize
