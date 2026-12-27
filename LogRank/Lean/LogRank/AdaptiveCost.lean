module

public import LogRank.RankQuestions

/-! A quantitative separation between a single higher-rank test
and arbitrarily adaptive bounded-rank tests on the same inputs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Queries

open LogRankConjecture
variable {X Y : Type} {d m n s r k t : ℕ} {f : X → Y → Bool}

open Grid FourTree

def order (k : ℕ) := 2^(k^12)

theorem order_height (k : ℕ) : height (order k) = k^12+1 := by
  rw [height,order,Nat.log_pow (by decide)]

theorem high_rank {a : ℕ} (hk : 2 ≤ k)
    (hp : height (order k) ≤ a^3) (hr : r^a ≤ order k) : r ≤ 2^(k^8) := by
  rw [order_height] at hp
  have hu : k^4 ≤ a := (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp (by
    rw [← pow_mul]; exact (Nat.le_succ _).trans hp)
  by_cases hz : r=0
  · simp [hz]
  apply (Nat.pow_le_pow_iff_left (by positivity : k^4 ≠ 0)).mp
  rw [← pow_mul,← pow_add]
  exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hz) hu).trans hr

theorem questions_lower {g : Layer (order k)} (hk : 2 ≤ k)
    (hc : height (order k) ≤ detCommComplexity g + height (height (order k)) + 4)
    (h : Via (k^6) d g) : k^9 ≤ 3200512*d := by
  have hh := height_twice (height_pos (order k))
  rw [order_height] at hh hc
  have hp := Nat.pow_le_pow_left hk 12
  have hl : k^12 ≤ 4 * detCommComplexity g := by omega
  have hs : Nat.sqrt (k^6) = k^3 := by
    rw [show 6 = 3+3 by decide,pow_add,Nat.sqrt_eq]
  have hu := h.upper
  rw [hs] at hu
  have h₃ : 0 < k^3 := by positivity
  have hv : detCommComplexity g ≤ d*(800128*k^3) :=
    hu.trans (Nat.mul_le_mul_left _ (by omega))
  apply Nat.le_of_mul_le_mul_right _ h₃
  rw [← pow_add]
  exact hl.trans ((Nat.mul_le_mul_left 4 hv).trans_eq (by ring))

end LogRank.Queries
