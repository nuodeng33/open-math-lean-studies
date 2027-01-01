import LegendreGridLetters

namespace LegendreGrid

open Matrix

variable {p : ℕ} [Fact p.Prime]

theorem forced_vector (hp : 18 < p)
    (x : ZMod p → ℤ) {c d : Option (ZMod p) → ℕ}
    (hc : balanced (table x) c) (hd : balanced (table x) d)
    (h : c none = d none) : c = d := by
  rw [read_table, h] at hc
  rw [read_table] at hd
  have he := unique_vector hp (hc.trans hd.symm)
  ext j
  cases j with
  | none => exact h
  | some i =>
    exact Int.ofNat_inj.mp (sign_inj (x i) (congrFun he i))

theorem no_piece (hp : 18 < p)
    {q : ℕ} {x : ZMod p → ℤ}
    (minimal : ∀ r : ℕ, 0 < r → paid (ZMod p) r → q ≤ r)
    (hx : first (ZMod p) *ᵥ x = (q : ℤ) • (second (ZMod p)).col 0)
    {c : Option (ZMod p) → ℕ} (hc : balanced (table x) c)
    (hle : c ≤ counts x q) : c = 0 ∨ c = counts x q := by
  by_cases h : c none = 0
  · exact Or.inl (forced_vector hp x hc (by simp [balanced]) h)
  have hs : paid (ZMod p) (c none) := ⟨_, (read_table x c).mp hc⟩
  have hq : q ≤ c none := minimal (c none) (Nat.pos_of_ne_zero h) hs
  exact Or.inr (forced_vector hp x hc (full_solution hx) (le_antisymm (hle none) hq))

theorem obstruction (hp : 36 ≤ p) :
    ∃ (x : ZMod p → ℤ) (q : ℕ), 0 < q ∧
      (∀ i j, table x i j = 1 ∨ table x i j = -1) ∧
      balanced (table x) (counts x q) ∧
      (∀ c ≤ counts x q, balanced (table x) c → c = 0 ∨ c = counts x q) ∧
      p ^ p ≤ 256 ^ p * q ^ 4 := by
  have h : 18 < p := by omega
  obtain ⟨q,hq,hg,hmin⟩ := shortest h
  have hlong := long_price h hq hg
  obtain ⟨x,hx⟩ := hg
  exact ⟨x, q, hq, entries x, full_solution hx,
    fun _ hc ht => no_piece h hmin hx ht hc, cost_growth hp hlong⟩

end LegendreGrid
