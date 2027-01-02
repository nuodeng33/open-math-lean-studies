import RowParitySharp

namespace RowParity

open Finset
open scoped Classical

theorem fill_size {n k : ℕ} (he : Even n) (hk : 0 < k) (hn : 2 ^ k ≤ n) :
    ∃ e, 2 ^ k + 2 * e = n := by
  have ht : Even (2 ^ k : ℕ) := (show Even (2 : ℕ) by decide).pow_of_ne_zero hk.ne'
  rw [Nat.even_iff] at he ht
  refine ⟨(n - 2 ^ k) / 2,?_⟩
  omega

theorem sharp_log {n : ℕ} (he : Even n) (hl : 2 ≤ n) :
    ∃ (ι : Type) (_inst : Fintype ι) (f : ι → Fin (Nat.log 2 n) → Bool),
      Fintype.card ι = n ∧ Critical f univ univ ∧
      ∀ s, Paired f univ s ↔ s.card < Nat.log 2 n := by
  have hk : 0 < Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by simpa using hl)
  obtain ⟨e,hc⟩ := fill_size he hk (Nat.pow_log_le_self _ (by omega))
  obtain ⟨ι,I,f,hi,ht⟩ := width_at (Nat.log 2 n) e
  exact ⟨ι,I,f,hi.trans hc,ht⟩

end RowParity
