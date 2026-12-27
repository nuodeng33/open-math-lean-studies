module

public import RankCompetition.NR01.CapStrip

/-!
A selector with one bit per wide field cannot cause a carry between fields. Thus a single multiplication simultaneously checks a whole rectangular product of positions.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

variable {x s v j t : ℕ}

def Spaced (s x : ℕ) : Prop :=
  ∀ i < s, 0 < i → ∀ j : ℕ, ¬hit (i + j*s) x

theorem Spaced.shift (h : Spaced s x) : Spaced s (x / 2^s) := by
  intro i hi hn j
  rw [hit,← Nat.testBit_add, Nat.add_assoc, ← Nat.succ_mul]
  exact h _ hi hn (j+1)

theorem Spaced.low (hs : 0 < s) (h : Spaced s x) :
    x % 2^s = if x.testBit 0 then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases he : k = 0
  · subst k
    rw [Nat.testBit_mod_two_pow,decide_eq_true hs,Bool.true_and]
    cases x.testBit 0 <;> rfl
  have hh : (x % 2^s).testBit k = false := by
    rw [Nat.testBit_mod_two_pow]
    by_cases hk : k < s
    · have hv := Bool.eq_false_iff.mpr (h k hk (by omega) 0)
      simpa [hk] using hv
    simp [hk]
  rw [hh]
  split
  · exact (Bool.eq_false_iff.mpr (mt Nat.testBit_one_eq_true_iff_self_eq_zero.mp he)).symm
  simp

theorem Spaced.product (h : Spaced s x) (hv : v < 2^s) (ht : t < s) (j : ℕ) :
    hit (t+j*s) (v*x) ↔ hit (j*s) x ∧ hit t v := by
  induction j generalizing x with
  | zero =>
    have he : v*x = 2^s*(v*(x/2^s)) + v*(x % 2^s) := by
      rw [Nat.mul_left_comm,← Nat.mul_add,Nat.div_add_mod]
    have hh : v*(x % 2^s) < 2^s := by
      rw [h.low (by omega)]
      split
      · simpa only [Nat.mul_one] using hv
      simp
    rw [Nat.zero_mul,Nat.add_zero,he,hit,below hh ht,h.low (by omega)]
    cases hx : x.testBit 0 <;> simp [hx,hit]
  | succ j ih =>
    have he : v*x = 2^s*(v*(x/2^s)) + v*(x % 2^s) := by
      rw [Nat.mul_left_comm,← Nat.mul_add,Nat.div_add_mod]
    have hh : v*(x % 2^s) < 2^s := by
      rw [h.low (by omega)]
      split
      · simpa only [Nat.mul_one] using hv
      simp
    rw [Nat.succ_mul,← Nat.add_assoc,he,hit,above hh,hit,Nat.testBit_add x (j*s) s]
    exact ih h.shift

theorem spaced_spread (x : ℕ) : Spaced width (spread x) := by
  intro i hi hn j hh
  have ht := (hit_both.mp hh).2
  exact hn.ne' ((repeat_single (by decide : 0 < width) hi _ j).mp ht).2

theorem rect_hit (ht : t < width) (hj : j < 128) :
    hit (t+j*width) (rect v x) ↔ hit t v ∧ hit j x := by
  rw [rect,trim,(spaced_spread x).product (Nat.mod_lt _ (Nat.two_pow_pos _)) ht j,spread_hit _ hj]
  simp only [hit,Nat.testBit_mod_two_pow,decide_eq_true ht,Bool.true_and,and_comm]

end RankCompetition.NR01.Odd.Ten.Verify
