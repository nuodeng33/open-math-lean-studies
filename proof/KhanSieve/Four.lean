module

public import KhanSieve.TerminalRanks

/-! The four largest pivots, with their exact ranks and a truncated counting function. -/
@[expose] public section
namespace MultiplicationBudget.KhanSieve
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

structure Four where
  x : ℕ
  y : ℕ
  u : ℕ
  v : ℕ
  deriving DecidableEq, Repr

structure Shape (D : Finset ℕ) (q : Four) : Prop where
  x : q.x ∈ D
  y : q.y ∈ D
  u : q.u ∈ D
  v : q.v ∈ D
  rx : rank D q.x = 0
  ry : rank D q.y = 1
  ru : rank D q.u = 2
  rv : rank D q.v = 3
  pos : 0 < q.v

def above4 (q : Four) (a : ℕ) :=
  if a < q.v then 4 else if a < q.u then 3 else if a < q.y then 2 else if a < q.x then 1 else 0

def has (q : Four) (a : ℕ) := a = q.x ∨ a = q.y ∨ a = q.u ∨ a = q.v

instance (q : Four) (a : ℕ) : Decidable (has q a) := by unfold has;infer_instance

variable {D : Finset ℕ} {a b z x y u v r k n e m h t : ℕ}

variable {q : Four}

lemma eq_rank (hx : a ∈ D) (hy : b ∈ D) (he : rank D a = rank D b) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · have := rank_lt h hy;omega
  · exact h
  have := rank_lt h hx;omega

namespace Shape

lemma order (h : Shape D q) : q.v < q.u ∧ q.u < q.y ∧ q.y < q.x := by
  have := h.rx
  have := h.ry
  have := h.ru
  have := h.rv
  refine ⟨?_,?_,?_⟩ <;> by_contra! bad <;> have := rank_le (D := D) bad <;> omega

lemma truncated (h : Shape D q) (a : ℕ) : above4 q a = min 4 (rank D a) := by
  have test {d : ℕ} (hd : d ∈ D) : a < d ↔ rank D d < rank D a :=
    ⟨fun ha => rank_lt ha hd,fun hr => by
      by_contra! h
      exact hr.not_ge (rank_le h)⟩
  simp only [above4,test h.v,test h.u,test h.y,test h.x,h.rv,h.ru,h.ry,h.rx]
  split_ifs <;> omega

lemma above (h : Shape D q) (a : ℕ) : above4 q a ≤ rank D a := by
  rw [h.truncated];exact min_le_right ..

lemma find (h : Shape D q) (ha : a ∈ D) (hr : rank D a ≤ 3) : has q a := by
  rcases (show rank D a = 0 ∨ rank D a = 1 ∨ rank D a = 2 ∨ rank D a = 3 by omega)
    with h₀|h₁|h₂|h₃
  · exact .inl (eq_rank ha h.x (h₀.trans h.rx.symm))
  · exact .inr (.inl (eq_rank ha h.y (h₁.trans h.ry.symm)))
  · exact .inr (.inr (.inl (eq_rank ha h.u (h₂.trans h.ru.symm))))
  exact .inr (.inr (.inr (eq_rank ha h.v (h₃.trans h.rv.symm))))

lemma top (h : Shape D q) {j : ℕ} (hj : j ∈ D) : j ≤ q.x := rank_zero h.rx hj

lemma below (h : Shape D q) (ha : a ∈ D) (hab : a < q.y) : a ≤ q.u := by
  by_contra! he
  have := rank_lt hab h.y
  have := rank_lt he ha
  have := h.ry
  have := h.ru
  omega

end Shape

end
end MultiplicationBudget.KhanSieve
