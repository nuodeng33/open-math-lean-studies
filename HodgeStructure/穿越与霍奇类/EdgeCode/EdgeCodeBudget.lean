import EdgeCodeSpan

namespace EdgeCode

variable {V : Type*} [Fintype V] {C : Submodule Bit (V → Bit)} {k : ℕ}

def complete (C : Submodule Bit (V → Bit)) (k : ℕ) :=
    ∀ x, parity x ∈ C → Build C k x

theorem generator_ok : available C k ≤ C := by
  apply Submodule.span_le.mpr
  exact fun _ hx => hx.1

theorem exact_budget : complete C k ↔ available C k = C := by
  constructor
  · intro h
    apply le_antisymm generator_ok
    intro x hx
    have hh : parity (lift x) ∈ C := by rwa [parity_lift]
    have := forward (h _ hh)
    rwa [parity_lift] at this
  · intro h x hx
    rwa [criterion, h]

theorem floor_cost (x : V → Bit) : cost (lift x) ≤ Fintype.card V := by
  calc
    _ ≤ ∑ _ : V, (1 : ℕ) :=
      Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (ZMod.val_lt (x i))
    _ = _ := by simp

theorem all_slots (h : Fintype.card V ≤ k) : complete C k := by
  rw [exact_budget]
  refine le_antisymm generator_ok ?_
  intro x hx
  exact Submodule.subset_span ⟨hx, (floor_cost _).trans h⟩

theorem strict_budget {x : V → Bit} (hx : x ∈ C) (hz : x ≠ 0)
    (hm : ∀ y ∈ C, y = 0 ∨ Fintype.card V ≤ cost (lift y))
    (h : complete C k) : Fintype.card V ≤ k := by
  by_contra! hlt
  have hb : C ≤ ⊥ := by
    rw [← exact_budget.mp h, available]
    apply Submodule.span_le.mpr
    intro y hy
    exact (hm y hy.1).resolve_right (not_le.mpr (hy.2.trans_lt hlt))
  exact hz (hb hx)

end EdgeCode
