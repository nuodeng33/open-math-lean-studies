import JetLengthFiltration

namespace JetLength

open Module
variable {K Q V : Type} [Field K] [AddCommGroup Q] [Module K Q]
  [AddCommGroup V] [Module K V] (c : ℕ → Q →ₗ[K] V)

theorem layer_seen {j n : ℕ} (h : j < n) : component c j ≤ seen c n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [seen]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hj|rfl
    · exact le_sup_of_le_left (ih hj)
    · exact le_sup_right

theorem term_seen {j n : ℕ} (h : j < n) (x : Q) (hx : ∀ i, i < j → c i x = 0) :
    c j x ∈ seen c n := by
  apply layer_seen c h
  exact ⟨⟨x, (vanishing_iff c x j).mpr hx⟩,rfl⟩

variable [FiniteDimensional K Q] [FiniteDimensional K V]

theorem telescope (n : ℕ) :
    finrank K (seen c n) + finrank K (vanishing c n) ≤ finrank K Q := by
  induction n with
  | zero => rw [seen, vanishing, finrank_bot, finrank_top, zero_add]
  | succ j ih =>
    have he := component_eq c j
    have hs := Submodule.finrank_sup_add_finrank_inf_eq (seen c j) (component c j)
    rw [seen]
    omega

theorem rank_bound (n : ℕ) (L : Submodule K V) (h : L ≤ seen c n) :
    finrank K L ≤ finrank K Q :=
  (Submodule.finrank_mono h).trans
    ((Nat.le_add_right _ _).trans (telescope c n))

end JetLength
