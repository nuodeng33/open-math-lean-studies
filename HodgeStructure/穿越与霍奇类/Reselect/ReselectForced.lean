import ReselectFinal

open Finset
open scoped Classical
noncomputable section
namespace Reselection

open PoleSequence (large_mul)

variable {z : ℕ → ℝ} {α : ℝ} {L Q : ℕ} {j p : ℕ → ℕ}


theorem Ready.no_integer {N n i k u v : ℕ} (r : Ready z α N L)
    (hn : N ≤ n) (hz : 0 ≤ z n) (ht : z n < α)
    (hi : z n*i = u) (hk : z n*k = v)
    (h : i < k) (hw : k ≤ i+L) : False := by
  have hp : 0 < k-i := Nat.sub_pos_of_lt h
  have le : u ≤ v := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [← hi,← hk]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.le) hz
  have he : z n*((k-i:ℕ):ℝ) = ((v-u:ℕ):ℝ) := by
    rw [Nat.cast_sub h.le,mul_sub,hi,hk,Nat.cast_sub le]
  have hu := (mul_lt_mul_of_pos_right ht (Nat.cast_pos.mpr hp)).trans_le
    (Nat.le_ceil _)
  have hl := r n hn (k-i) hp (by omega)
  rw [he] at hu hl
  have hu' := Nat.cast_lt.mp hu
  have hl' : ⌈α*(k-i:ℕ)⌉₊ < v-u+1 := by
    have hh : (⌈α*(k-i:ℕ)⌉₊:ℝ) < ((v-u:ℕ):ℝ)+1 := by linarith
    exact_mod_cast hh
  omega

variable {A : ℕ → Set (ℕ → ℕ)} {Q L D : ℕ} {n m : ℕ} {f : ℕ → ℕ}


/-- For every fixed width W at least L, every optimal ratio table
has the same, unique record position inside the last W indices. -/
theorem Family.forced (h : Family A Q L D) (W : ℕ) (hw : L ≤ W) :
    ∃ N ≥ Q, ∀ n ≥ N, ∃ j : ℕ, 0 < j ∧ j ≤ n ∧ n < j+L ∧
      ∀ f ∈ A n, rate f n = best A n →
        ∀ i : ℕ, i ≤ n → n < i+W → (rate f n*i = f i ↔ i = j) := by
  obtain ⟨j,p,t⟩ := h.tail
  obtain ⟨N,hN,r⟩ := t.prepare W
  refine ⟨N,hN,?_⟩
  intro n hn
  have hq := hN.trans hn
  obtain ⟨ha,hb,hc⟩ := t.position n hq
  refine ⟨j n,ha,hb,hc,?_⟩
  intro f hf hv
  have unique (i : ℕ) (hi : i ≤ n) (h' : n < i+W) (he : rate f n*i = f i) :
      i = j n := by
    rw [hv] at he
    rcases lt_trichotomy i (j n) with ht|ht|ht
    · exact (r.no_integer hn (t.lower _ hq) (t.below _ hq) he (t.ratio _ hq)
        ht (by omega)).elim
    · exact ht
    exact (r.no_integer hn (t.lower _ hq) (t.below _ hq) (t.ratio _ hq) he
      ht (by omega)).elim
  intro i hi hi'
  refine ⟨unique _ hi hi',?_⟩
  intro h'
  obtain ⟨k,_,hk,hk',he⟩ := h.late _ hq f hf
  rw [h',← unique k hk (by omega) he]
  exact he


end Reselection
end
