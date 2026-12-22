module

public import ShiftProfiles.Uniform

@[expose] public section
namespace MultiplicationBudget.ShiftProfiles
open Polynomial CutRanks Variations
noncomputable section

open Module Submodule Slots

variable {K : Type} [Field K] [CharZero K] {P : Route K}
  {b m r n t i a l q J B D N : ℕ} {s : ℕ → ℕ} {A : ℕ → ℝ} {d : ℝ} {W : Space K}

/-- A robust lower bound on the entire shifted dimension, after N deletions. -/
def Wide (r N : ℕ) (X : Space K) (v : ℝ) :=
  ∀ W ≤ X, finrank K X ≤ finrank K W + N → v ≤ score W r

lemma at_ceiling (valid : P.Valid b n) (hn : n ≤ m) (target : Targets m r a l J B D d A)
    (assign : Assigned s (P.loss ⊤) a l d t) (cap : Capped s a i J)
    (tn : t ≤ n) (ai : a ≤ i) (hi : i < t)
    (qj : q ≤ J) (room : (l:ℝ)*(N+(B:ℝ)) < ((J-q:ℕ):ℝ)*d)
    (reached : J ≤ s i) : Wide r N (P.V i) (A q) := by
  have fill := assign.many ai hi (show q+(J-q) ≤ s i by omega)
  rw [Nat.add_sub_of_le qj,cap.empty,Nat.cast_zero,sub_zero] at fill
  have thick : N+B < count s a i q := by
    by_contra! bad
    have le : (count s a i q:ℝ) ≤ N+(B:ℝ) := by exact_mod_cast bad
    have cmp := mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α := ℝ) l)
    have pos : 0 ≤ ((J-q:ℕ):ℝ)*(P.loss ⊤ i) := by positivity
    linarith only [room,fill,cmp,pos]
  intro W hw upper
  rw [history_dim (valid.history (hi.le.trans tn))] at upper
  have later : Capped s a i J := cap
  have restricted : Assigned s (P.loss ⊤) a l d i :=
    ⟨fun j aj ji => assign.paid j aj (ji.trans hi),
      fun j aj ji => assign.earlier j aj (ji.trans hi)⟩
  exact uniform valid hn target restricted later le_rfl (hi.le.trans tn) hw qj
    (by unfold deficit;omega)

theorem limited_slots (valid : P.Valid b n) (hn : n ≤ m) (target : Targets m r a l J B D d A)
    (assign : Assigned s (P.loss ⊤) a l d t) (tn : t ≤ n)
    (qj : q ≤ J) (room : (l:ℝ)*(N+(B:ℝ)) < ((J-q:ℕ):ℝ)*d)
    (weak : ∀ i, a ≤ i → i < t → ¬ Wide r N (P.V i) (A q)) : Capped s a t J := by
  intro i ai hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_contra! bad
    exact weak i ai hi (at_ceiling valid hn target assign
      (fun j aj ji => ih j ji aj (ji.trans hi)) tn ai hi qj room bad)

end
end MultiplicationBudget.ShiftProfiles
