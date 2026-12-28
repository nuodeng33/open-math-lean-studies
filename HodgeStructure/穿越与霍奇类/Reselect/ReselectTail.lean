import SlopeData
import Mathlib.Algebra.Order.Floor.Ring

open Finset
open scoped Classical
noncomputable section
namespace Reselection

open PoleSequence (large_mul)

/-- No relation between successive representations is assumed.
Only the optimal ratios are monotone. -/
structure Tail (z : ℕ → ℝ) (j p : ℕ → ℕ) (Q L : ℕ) (α : ℝ) : Prop where
  size : 0 < L
  positive : 0 < α
  lower : ∀ n ≥ Q, 0 ≤ z n
  up : ∀ n ≥ Q, ∀ m ≥ n, z n ≤ z m
  below : ∀ n ≥ Q, z n < α
  close : ∀ x < α, ∃ n ≥ Q, x < z n
  position : ∀ n ≥ Q, 0 < j n ∧ j n ≤ n ∧ n < j n + L
  ratio : ∀ n ≥ Q, z n * j n = p n

variable {z : ℕ → ℝ} {α : ℝ} {L Q : ℕ} {j p : ℕ → ℕ}

theorem Tail.cut (h : Tail z j p Q L α) {k : ℕ} (hk : 0 < k) :
    ∃ i ≥ Q, (⌈α*k⌉₊:ℝ)-1 < z i*k := by
  have ha := Nat.ceil_lt_add_one (mul_nonneg h.positive.le (Nat.cast_nonneg k))
  have hb : ((⌈α*k⌉₊:ℝ)-1)/k < α :=
    (div_lt_iff₀ (Nat.cast_pos.mpr hk)).mpr (by linarith)
  obtain ⟨i,hi,hj⟩ := h.close _ hb
  exact ⟨i,hi,(div_lt_iff₀ (Nat.cast_pos.mpr hk)).mp hj⟩

def Ready (z : ℕ → ℝ) (α : ℝ) (N M : ℕ) :=
  ∀ n ≥ N, ∀ k : ℕ, 0 < k → k ≤ M → (⌈α*k⌉₊:ℝ)-1 < z n*k

theorem Tail.prepare (h : Tail z j p Q L α) (M : ℕ) :
    ∃ N ≥ Q, Ready z α N M := by
  induction M with
  | zero => exact ⟨Q,le_rfl,by intro _ _ _ _ h;omega⟩
  | succ m ih =>
    obtain ⟨N,hN,hp⟩ := ih
    obtain ⟨i,hi,hm⟩ := h.cut (Nat.succ_pos m)
    refine ⟨max N i,hN.trans (le_max_left _ _),?_⟩
    intro n hn k hk hk'
    rcases hk'.eq_or_lt with e|e
    · subst k
      exact hm.trans_le (mul_le_mul_of_nonneg_right
        (h.up i hi n ((le_max_right _ _).trans hn)) (Nat.cast_nonneg _))
    exact hp n ((le_max_left _ _).trans hn) k hk (by omega)

theorem Tail.step (h : Tail z j p Q L α) {N n m : ℕ} (hN : Q ≤ N)
    (hr : Ready z α N (3*L)) (hn : N ≤ n) (hl : n+L ≤ m) (hu : m ≤ n+2*L) :
    j n < j m ∧ j m - j n < 3*L ∧
    (p n:ℝ) + (⌈α*(j m-j n:ℕ)⌉₊:ℝ) ≤ p m := by
  have ha := h.position n (by omega)
  have hb := h.position m (by omega)
  have he : j n < j m := by omega
  have ht : j m-j n < 3*L := by omega
  have hf := hr n hn (j m-j n) (by omega) ht.le
  have hm := mul_le_mul_of_nonneg_right (h.up n (by omega) m (by omega))
    (Nat.cast_nonneg (j m))
  rw [Nat.cast_sub he.le] at hf
  have hs : (p n:ℝ) + (⌈α*((j m:ℝ)-(j n:ℝ))⌉₊:ℝ) < (p m:ℝ)+1 := by
    linarith [h.ratio n (by omega),h.ratio m (by omega)]
  rw [← Nat.cast_sub he.le] at hs
  refine ⟨he,ht,?_⟩
  have hs' : p n + ⌈α*(j m-j n:ℕ)⌉₊ < p m+1 := by exact_mod_cast hs
  exact_mod_cast (Nat.le_of_lt_succ hs')

end Reselection
end
