module

public import LogRank.SlotMenuGroup

/-! A two-sided order bound for the number of mask pairs, including arbitrary real readouts and closure errors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotMenu

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real PairBlock StructureCompetition SlotMove
variable {D T : Type} {s t ε Γ : ℝ} {j : ℕ}

open SlotMix

theorem enough_groups (hn : 16 ≤ n) (hk : 12*n+2 ≤ k) (hj : 2^26 * letters n ≤ j*k) :
    slots n ≤ j * (k/(12*n+2)) := by
  let h := k / (12*n+2)
  have hp : 0 < h := Nat.div_pos hk (by omega)
  have hu : k ≤ 26*n*h := by
    have hv : k < (h+1)*(12*n+2) := (Nat.div_lt_iff_lt_mul
      (by omega : 0 < 12*n+2)).mp (Nat.lt_succ_self _)
    apply hv.le.trans
    calc
      _ ≤ (2*h)*(13*n) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 26*n)
  calc
    _ = 26*(slots n*n) := by ring
    _ ≤ 26*(2^21 * letters n) := Nat.mul_le_mul_left _ (slot_top n)
    _ ≤ 2^26 * letters n := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)
    _ ≤ j*(26*n*h) := hj.trans (Nat.mul_le_mul_left _ hu)
    _ = j*h*(26*n) := by ring

theorem many (hn : 16 ≤ n) (hk : 12*n+2 ≤ k) (hj : 2^26 * letters n ≤ j*k)
    (ht : 1 ≤ t) : cost n k t j = 0 :=
  upper (enough_groups hn hk hj) (Nat.div_mul_le_self _ _) ht

theorem scarce (hn : 16 ≤ n) (hj : 1 ≤ j) (h : j*k ≤ letters n)
    (ht : 0 ≤ t) (hl : 2*t ≤ letters n) : 1/2 ≤ cost n k t j := by
  have h₀ : (0:ℝ) < letters n := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt (large n))
  apply le_trans _ (SlotMenu.lower hn h hj ht)
  rw [le_sub_comm,div_le_iff₀ (by positivity)]
  linarith only [hl]

theorem gap (hn : 16 ≤ n) (hk : 12*n+2 ≤ k) (hb : k ≤ letters n)
    (ht : 1 ≤ t) (hl : 2*t ≤ letters n) :
    1/2 ≤ Gamma (fun z : Members n k => attainable t z) (target n) := by
  unfold Gamma
  rw [adaptive hk ht,sub_zero]
  exact scarce hn le_rfl (by simpa using hb) (zero_le_one.trans ht) hl

/-- The same bit budget and the same squared-norm cap are used before
and after adaptation. The number of policies needed to cross error one half
is within a universal factor of the number giving error zero. -/
theorem tradeoff (hn : 16 ≤ n) (hk : 12*n+2 ≤ k) (hb : 2*k ≤ letters n) :
    W_inf (fun z : Members n k => attainable k z) (target n) = 0 ∧
    1/2 ≤ Gamma (fun z : Members n k => attainable k z) (target n) ∧
    (∀ j : ℕ, 1 ≤ j → j*k ≤ letters n → 1/2 ≤ cost n k k j) ∧
    (∀ j : ℕ, 2^26 * letters n ≤ j*k → cost n k k j = 0) := by
  have ht : 1 ≤ (k:ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hl : 2*(k:ℝ) ≤ letters n := by exact_mod_cast hb
  exact ⟨adaptive hk ht,gap hn hk (by omega) ht hl,
    fun _ hj h => scarce hn hj h (by positivity) hl,fun _ hj => many hn hk hj ht⟩

end LogRank.SlotMenu
