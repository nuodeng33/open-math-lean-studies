module

public import ShiftProfiles.Slots

@[expose] public section
namespace MultiplicationBudget.ShiftProfiles
open Polynomial CutRanks Variations
noncomputable section

namespace Slots

variable {s c : ℕ → ℕ} {a t i j y z l : ℕ} {d : ℝ}

structure Assigned (s c : ℕ → ℕ) (a l : ℕ) (d : ℝ) (t : ℕ) : Prop where
  paid : ∀ i, a ≤ i → i < t → 2*(l:ℝ)*load s a i (s i) ≤ 2*d+c i
  earlier : ∀ i, a ≤ i → i < t → ∀ j, j < s i → 2*d+c i < 2*(l:ℝ)*load s a i j

lemma place (hd : 0 ≤ d) (s c : ℕ → ℕ) (a l i : ℕ) :
    ∃ j, 2*(l:ℝ)*load s a i j ≤ 2*d+c i ∧
      ∀ y < j, 2*d+c i < 2*(l:ℝ)*load s a i y := by
  classical
  have fits : ∃ j, 2*(l:ℝ)*load s a i j ≤ 2*d+c i := by
    let j := (∑ k ∈ Finset.range i, s k) + 1
    have empty : (Finset.range i).filter (fun k => a ≤ k ∧ s k = j) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro k hk
      obtain ⟨mem,_,eq⟩ := Finset.mem_filter.mp hk
      have le := Finset.single_le_sum (f := s) (fun _ _ => Nat.zero_le _) mem
      unfold j at eq
      omega
    refine ⟨j,?_⟩
    rw [load,empty,Finset.card_empty,Nat.cast_zero,mul_zero]
    positivity
  exact ⟨Nat.find fits,Nat.find_spec fits,fun _ h => lt_of_not_ge (Nat.find_min fits h)⟩

theorem assign (hd : 0 ≤ d) (c : ℕ → ℕ) (a l t : ℕ) :
    ∃ s, Assigned s c a l d t := by
  induction t with
  | zero => exact ⟨fun _ => 0,fun _ _ h => (Nat.not_lt_zero _ h).elim,
      fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ t ih =>
    obtain ⟨s,h⟩ := ih
    obtain ⟨j,hj,low⟩ := place hd s c a l t
    let f := Function.update s t j
    have equal {i : ℕ} (hi : i < t) : f i = s i := Function.update_of_ne hi.ne _ _
    have same (i : ℕ) (hi : i ≤ t) (k : ℕ) : load f a i k = load s a i k :=
      agree (fun _ hx => equal (hx.trans_le hi)) _ _
    have head : f t = j := Function.update_self ..
    refine ⟨f,?_,?_⟩
    · intro i ai hi
      rw [same i (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt|rfl
      · rw [equal lt]; exact h.paid _ ai lt
      rw [head];exact hj
    intro i ai hi k smaller
    rw [same i (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt|rfl
    · rw [equal lt] at smaller; exact h.earlier _ ai lt _ smaller
    rw [head] at smaller;exact low k smaller

lemma Assigned.sorted (h : Assigned s c a l d t) (ht : i ≤ t) : Antitone (load s a i) := by
  induction i with
  | zero =>
    intro x y _
    simp [load]
  | succ i ih =>
    intro x y le
    have base := ih (by omega) le
    rw [next,next]
    by_cases add : a ≤ i ∧ s i = y
    · rw [ite_eq_left add]
      rcases le.eq_or_lt with rfl|lt
      · rw [ite_eq_left add]
      obtain ⟨ai,rfl⟩ := add
      have better := (h.paid _ ai ht).trans_lt (h.earlier _ ai ht x lt)
      have strict : load s a i (s i) < load s a i x := by
        exact_mod_cast lt_of_mul_lt_mul_left better (by positivity)
      omega
    rw [ite_eq_right add]
    omega

end Slots

end
end MultiplicationBudget.ShiftProfiles
