module

public import KhanSieve.Pairing

/-! Two forced slots rule out large downward moves of a repeated maximum. -/
@[expose] public section
namespace MultiplicationBudget.KhanSieve
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

variable {D : Finset ℕ} {a b z x y u v r k n e m h t : ℕ}
variable {q : Four}

lemma drop_floor (h : Shape D q) (hf : fee D k q.y q.y z ≤ 3)
    (hd : q.x = 2*q.y) :
    q.y+q.v ≤ z ∧ (z < q.y+q.u → 3 ≤ fee D k q.y q.y z) := by
  obtain ⟨hv,hu,_⟩ := h.order
  have h₀ := h.pos
  have head (hz : z < q.y+q.u) : q.u ∈ forced D q.y q.y z :=
    forced_higher h h.u (by omega) hu (by omega) hz
  have hr := h.ry
  constructor
  · by_contra! hl
    have ht : q.v ∈ forced D q.y q.y z := forced_higher h h.v h₀ (by omega) (by omega) hl
    have sub : ({q.u,q.v} : Finset ℕ) ⊆ forced D q.y q.y z := by
      intro t h
      rw [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl
      · exact head (by omega)
      exact ht
    have le := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem (by simpa using hv.ne'),Finset.card_singleton] at le
    unfold fee at hf
    omega
  intro hl
  have := Finset.card_pos.mpr ⟨_,head hl⟩
  unfold fee
  omega

lemma cross_floor (h : Shape D q) (hf : fee D k q.y q.u z ≤ 3)
    (hd : q.x = q.y+q.u) : q.y+q.v ≤ z := by
  by_contra! hl
  have hu := h.order.1
  have ht : q.v ∈ forced D q.y q.u z := forced_higher h h.v h.pos hu (by omega) hl
  have := Finset.card_pos.mpr ⟨_,ht⟩
  have := h.ry
  have := h.ru
  unfold fee at hf
  omega

def RepeatBound (D : Finset ℕ) (a b z : ℕ) : Prop :=
  ∀ q, Shape D q → a = q.y → b = q.y → q.x = 2*q.y → z ≤ q.y+q.u

lemma new_high (tr : Track D k e) (h : Shape D q) (ok : Choice D a b z)
    (hf : fee D k a b z ≤ 3) : q.y < z := by
  have ho := h.order
  have hp := h.pos
  have hs := h.doubling tr
  cases pair_cases h ok hf with
  | xx | xy | xu | xv => rw [h.high_unchanged ok (by omega) (by omega)];omega
  | yy =>
    by_cases hd : q.x = 2*q.y
    · have := (drop_floor h hf hd).1;omega
    rw [h.high_unchanged ok (by omega) (by omega)]
    omega
  | yu =>
    by_cases hd : q.x = q.y+q.u
    · have := cross_floor h hf hd;omega
    rw [h.high_unchanged ok (by omega) (by omega)]
    omega

end
end MultiplicationBudget.KhanSieve
