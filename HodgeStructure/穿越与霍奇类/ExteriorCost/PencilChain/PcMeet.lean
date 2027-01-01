import PcTurn

namespace PencilChain

variable {K H V : Type} [Field K]
variable [AddCommGroup H] [Module K H] [AddCommGroup V] [Module K V]
variable {P : ℕ → Module.End K V} {U : ℕ → V →ₗ[K] H} {D : ℕ → H →ₗ[K] V}

def Here (P : ℕ → Module.End K V) (i n : ℕ) (v : V) :=
    ∀ j, i ≤ j → j ≤ i+n → P j v = v

theorem every (h : Tubes P U D) (i n : ℕ) (v : V) :
    Here P i n (row P i n v) := by
  intro j a b
  induction n generalizing i with
  | zero =>
    have z : j=i := by omega
    subst j
    exact less h i 0 _
  | succ n ih =>
    by_cases e : j = i
    · subst j
      exact less h _ _ _
    rw [more,h.commute,ih _ (by omega) (by omega)]

theorem fix (i n : ℕ) (v : V) (h : Here P i n v) :
    row P i n v = v := by
  induction n generalizing i with
  | zero => exact h i le_rfl le_rfl
  | succ n ih =>
    have e : Here P (i+1) n v := by
      intro j a b
      exact h j (by omega) (by omega)
    rw [more,ih _ e,h i le_rfl (by omega)]

def Exact (P : ℕ → Module.End K V) (U : ℕ → V →ₗ[K] H)
    (D : ℕ → H →ₗ[K] V) := ∀ i v, P i v = v →
    (U i v = 0 → v = 0) ∧ ∃ x, D i x = v

end PencilChain
