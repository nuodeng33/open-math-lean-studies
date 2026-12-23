module

public import FrequencyPacking.Diameter

@[expose] public section
namespace MultiplicationBudget.FrequencyPacking
open Finset MeasureTheory Set Filter
noncomputable section

variable {A B : Set ℝ} {a b L M : ℝ} {k j : ℕ} {U : Finset ℕ}

lemma split_box (box : A ⊆ Set.Icc a (a+L)) :
    A = (A ∩ Set.Icc a (a+L/2)) ∪ (A ∩ Set.Icc (a+L/2) (a+L/2+L/2)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨lo,hi⟩ := box hx
    rcases le_total x (a+L/2) with h|h
    · exact Or.inl ⟨hx,lo,h⟩
    exact Or.inr ⟨hx,h,by linarith⟩
  exact fun h => h.elim And.left And.left

lemma dyadic (pos : 0 ≤ L) (d : ℕ)
    (box : A ⊆ Set.Icc a (a+length L k))
    (levels : ∀ j ∈ U, k ≤ j ∧ j < k+d) (narrow : ∀ j ∈ U, Excludes A L j) :
    volume.real A ≤ length L k / 2^U.card := by
  induction d generalizing k A U a with
  | zero =>
    have eq : U = ∅ := Finset.eq_empty_of_forall_notMem
      (fun j hj => by have := levels j hj;omega)
    rw [eq,Finset.card_empty,pow_zero,div_one]
    exact volume_bound box (by unfold length;positivity)
  | succ d ih =>
    by_cases yes : k ∈ U
    · obtain ⟨b,hb⟩ := (narrow k yes).narrower box
      have next : ∀ j ∈ U.erase k, k+1 ≤ j ∧ j < k+1+d := by
        intro j hj
        obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
        have := levels _ mem
        omega
      refine (ih hb next (fun j hj => narrow j (Finset.mem_of_mem_erase hj))).trans_eq ?_
      have pow : (2:ℝ)^U.card = 2*2^(U.erase k).card := by
        rw [←pow_succ',Finset.card_erase_add_one yes]
      rw [half,div_div,pow]
    have next : ∀ j ∈ U, k+1 ≤ j ∧ j < k+1+d := by
      intro j hj
      have := levels j hj
      have : j ≠ k := fun h => yes (h ▸ hj)
      omega
    have piece (b : ℝ) :
        volume.real (A ∩ Set.Icc b (b+length L k/2)) ≤ length L (k+1) / 2^U.card := by
      rw [←half]
      exact ih Set.inter_subset_right next
        (fun j hj => (narrow j hj).subset Set.inter_subset_left)
    calc
      _ = _ := congrArg volume.real (split_box box)
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ _ := add_le_add (piece _) (piece _)
      _ = _ := by rw [half]; ring

theorem packing (pos : 0 ≤ L) (box : A ⊆ Set.Icc a (a+L))
    (narrow : ∀ j ∈ U, Excludes A L j) :
    volume.real A ≤ L / 2^U.card := by
  have start : length L 0 = L := by simp [length]
  rw [←start] at box ⊢
  exact dyadic pos (U.sup id+1) box
    (fun j hj => ⟨Nat.zero_le _,by rw [Nat.zero_add];exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)⟩) narrow

end
end MultiplicationBudget.FrequencyPacking
