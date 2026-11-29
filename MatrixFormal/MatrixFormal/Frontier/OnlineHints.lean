import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! A counting barrier for one proposed use of thin-hint algorithms in plain
online Boolean matrix--vector multiplication. The only information about a
previously unseen b-bit block given to a fixed decoder is k indices from a
preannounced m-element dictionary (plus a padding symbol). Even with public
randomness and per-input success 2/3, exponentially many transcripts are
required. This is not a running-time lower bound for general online algorithms. -/
namespace OnlineHints

open Finset
abbrev Block (b : ℕ) := Fin b → Bool
abbrev Transcript (m k : ℕ) := Fin k → Fin (m+1)

theorem exact_dictionary {b m k : ℕ} (enc : Block b → Transcript m k)
    (dec : Transcript m k → Block b) (ok : Function.LeftInverse dec enc) :
    2^b ≤ (m+1)^k := by
  simpa [Block, Transcript, Fintype.card_pi] using Fintype.card_le_of_injective enc ok.injective

theorem random_dictionary {R : Type*} [Fintype R] [Nonempty R] {b m k : ℕ}
    (enc : R → Block b → Transcript m k) (dec : R → Transcript m k → Block b)
    (ok : ∀ v, 2 * Fintype.card R ≤
      3 * (Finset.univ.filter fun r => dec r (enc r v) = v).card) :
    2 * 2^b ≤ 3 * (m+1)^k := by
  classical
  let hits (r : R) (v : Block b) : ℕ := if dec r (enc r v) = v then 1 else 0
  have cap (r : R) : (∑ v, hits r v) ≤ (m+1)^k := by
    let good := Finset.univ.filter fun v : Block b => dec r (enc r v) = v
    have hinj : Set.InjOn (enc r) (good : Set (Block b)) := by
      intro x hx y hy h
      exact ((Finset.mem_filter.mp hx).2.symm.trans (congrArg (dec r) h)).trans
        (Finset.mem_filter.mp hy).2
    have hcard : good.card ≤ Fintype.card (Transcript m k) :=
      (Finset.card_image_of_injOn hinj) ▸ Finset.card_le_univ (good.image (enc r))
    have hm : Fintype.card (Transcript m k) = (m+1)^k := by simp [Transcript, Fintype.card_pi]
    simpa only [hits, good, Finset.card_filter, hm] using hcard
  have bound (v : Block b) : 2 * Fintype.card R ≤ 3 * ∑ r, hits r v := by
    simpa only [hits, Finset.card_filter] using ok v
  have count : (2 * 2^b) * Fintype.card R ≤ (3 * (m+1)^k) * Fintype.card R := by
    calc
     _ = ∑ _ : Block b, 2 * Fintype.card R := by simp [Block, Fintype.card_pi]; ring
     _ ≤ ∑ v : Block b, 3 * ∑ r, hits r v := Finset.sum_le_sum fun v _ => bound v
     _ = 3 * ∑ r, ∑ v, hits r v := by rw [← Finset.mul_sum, Finset.sum_comm]
     _ ≤ 3 * ∑ _ : R, (m+1)^k := Nat.mul_le_mul_left _ (Finset.sum_le_sum fun r _ => cap r)
     _ = _ := by simp; ring
  exact (Nat.mul_le_mul_right_iff Fintype.card_pos).mp count

#print axioms random_dictionary
end OnlineHints
