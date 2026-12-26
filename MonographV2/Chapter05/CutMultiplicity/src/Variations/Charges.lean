module

public import Variations.Freeze

@[expose] public section
namespace MultiplicationBudget.Variations
open Polynomial CutRanks
noncomputable section

open Module Submodule ReverseBounds

variable {K : Type} [Field K] [CharZero K] {b n i j : ℕ} {V : Space K}
  {P : Route K} {S T : Directions K}

namespace Route

def first (P : Route K) (S : Directions K) (i : ℕ) :=
  (P.freeze S i).map (atPoly (P.f i))
def second (P : Route K) (S : Directions K) (i : ℕ) :=
  (P.half S i).map (atPoly (P.g i))

/-- Parameter loss from restrictions on the first operand and then
on the second operand while holding the first fixed. -/
def loss (P : Route K) (S : Directions K) (i : ℕ) :=
  2*(i+2) - (finrank K (P.first S i) + finrank K (P.second S i))

lemma Valid.first_le (h : P.Valid b n) (hi : i < n) (S : Directions K) :
    P.first S i ≤ P.V i := by
  rintro _ ⟨d,hd,rfl⟩
  exact h.preserve hi.le hd (h.gate i hi).left

lemma Valid.second_le (h : P.Valid b n) (hi : i < n) (S : Directions K) :
    P.second S i ≤ P.V i := by
  rintro _ ⟨d,hd,rfl⟩
  exact h.preserve hi.le (show d ∈ P.freeze S i from hd.1) (h.gate i hi).right

lemma Valid.bound_first (h : P.Valid b n) (hi : i < n) (S : Directions K) :
    Bound (P.first S i) (i+2) := (history_bound (h.history hi.le)).mono (h.first_le hi S)

lemma Valid.bound_second (h : P.Valid b n) (hi : i < n) (S : Directions K) :
    Bound (P.second S i) (i+2) := (history_bound (h.history hi.le)).mono (h.second_le hi S)

lemma Valid.loss_eq (h : P.Valid b n) (hi : i < n) (S : Directions K) :
    P.loss S i + (finrank K (P.first S i) + finrank K (P.second S i)) = 2*(i+2) :=
  Nat.sub_add_cancel (by have := (h.bound_first hi S).le;have := (h.bound_second hi S).le;omega)

lemma Valid.loss_mono (h : P.Valid b n) (hi : i < n) (sub : S ≤ T) :
    P.loss T i ≤ P.loss S i := by
  have left : P.first S i ≤ P.first T i := Submodule.map_mono (P.freeze_mono sub i)
  have right : P.second S i ≤ P.second T i :=
    Submodule.map_mono (inf_le_inf (P.freeze_mono sub i) le_rfl)
  have := (h.bound_first hi T).finite
  have := (h.bound_second hi T).finite
  exact Nat.sub_le_sub_left (Nat.add_le_add (Submodule.finrank_mono left)
    (Submodule.finrank_mono right)) _

def codim (S : Directions K) := finrank K (Diff K ⧸ S)
def finite (S : Directions K) := FiniteDimensional K (Diff K ⧸ S)

lemma Valid.step (h : P.Valid b n) (hi : i < n) (hf : finite (P.freeze S i)) :
    finite (P.freeze S (i+1)) ∧
      codim (P.freeze S (i+1)) + P.loss S i = codim (P.freeze S i) + 2*(i+2) := by
  unfold finite at hf ⊢
  have hf₁ := (h.bound_first hi S).finite
  have hf₂ := (h.bound_second hi S).finite
  unfold first at hf₁
  unfold second at hf₂
  obtain ⟨hh,eq₁⟩ := jump (P.freeze S i) (atPoly (P.f i)) (P.half S i) rfl
  obtain ⟨hh',eq₂⟩ := jump (P.half S i) (atPoly (P.g i)) (P.freeze S (i+1)) rfl
  have pay := h.loss_eq hi S
  unfold first second at pay
  unfold codim
  exact ⟨hh',by omega⟩

theorem Valid.total (h : P.Valid b n) (hi : i ≤ n) (hf : finite S) :
    finite (P.freeze S i) ∧
    codim (P.freeze S i) + ∑ j ∈ Finset.range i, P.loss S j = codim S + i^2 + 3*i := by
  induction i with
  | zero => exact ⟨hf,by simp [freeze]⟩
  | succ i ih =>
    obtain ⟨f,le⟩ := ih (by omega)
    obtain ⟨f',cost⟩ := h.step hi f
    refine ⟨f',?_⟩
    rw [Finset.sum_range_succ]
    nlinarith only [le,cost]

end Route

end
end MultiplicationBudget.Variations
