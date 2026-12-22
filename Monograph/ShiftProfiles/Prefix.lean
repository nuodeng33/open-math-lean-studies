module

public import ShiftProfiles.Transfer

@[expose] public section
namespace MultiplicationBudget.ShiftProfiles
open Polynomial CutRanks Variations
noncomputable section

open Module Submodule ReverseBounds BudgetAsymptotics.Circuit

variable {K : Type} [Field K] {P : Route K} {b n t i j : ℕ} {J : Finset ℕ} {W : Space K}

/-- Include 1 and X as positions zero and one when eliminating a subspace. -/
def register (P : Route K) : ℕ → K[X]
  | 0 => 1
  | 1 => X
  | i+2 => P.product i

lemma add_last (i : ℕ) : Finset.range (i+1) = insert i (Finset.range i) := by
  ext j
  simp only [Finset.mem_range,Finset.mem_insert]
  omega

theorem registers (h : P.Valid b n) (hi : i ≤ n) :
    collect (register P) (Finset.range (i+2)) = P.V i := by
  induction i with
  | zero =>
    rw [h.init,add_last,add_last,Finset.range_zero,
      collect_insert,collect_insert,collect_empty,bot_sup_eq,register,register]
    rw [inputs,span_insert,sup_comm]
  | succ i ih =>
    rw [Nat.succ_add,add_last,collect_insert,ih (by omega),register,(h.gate _ hi).next]
    rfl

lemma register_fixed [CharZero K] {d : Diff K} (hd : d ∈ P.freeze ⊤ i) (lt : j < i+2) :
    vary d (register P j) = 0 := by
  match j with
  | 0 => exact vary_unit d
  | 1 => exact vary_X d
  | j+2 => exact P.product_fixed hd (by omega : j < i)

def ordered (P : Route K) (W : Space K) (t : ℕ) (J : Finset ℕ) :=
  Echelon W (register P) (Finset.range (t+2)) J

theorem choose_order (h : P.Valid b n) (ht : t ≤ n) (hw : W ≤ P.V t) :
    ∃ J, ordered P W t J ∧ finrank K W + J.card = t+2 := by
  obtain ⟨J,ord⟩ := echelon W (register P) (Finset.range (t+2))
    ((history_bound (h.history ht)).mono hw).finite
  have count := ord.count
  rw [registers h ht,sup_eq_right.mpr hw,history_dim (h.history ht)] at count
  exact ⟨J,ord,count⟩

lemma ordered.subspace (ord : ordered P W t J) (h : P.Valid b n) (ht : t ≤ n)
    (hi : i ≤ t) : P.V i ≤ W ⊔ collect (register P) (prior J (i+2)) := by
  rw [←registers h (hi.trans ht)]
  apply collected
  intro j hj
  have lt := Finset.mem_range.mp hj
  by_cases mem : j ∈ J
  · exact mem_sup_right (at_mem _ (Finset.mem_filter.mpr ⟨mem,lt⟩))
  have sub : prior J j ⊆ prior J (i+2) := by
    intro k hk
    obtain ⟨kj,kj'⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨kj,kj'.trans lt⟩
  exact (sup_le_sup_left (collect_subset _ sub) W) (ord.earlier j
    (Finset.mem_range.mpr (by omega)) mem)

end
end MultiplicationBudget.ShiftProfiles
