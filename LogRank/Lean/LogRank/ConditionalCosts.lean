module

public import LogRank.RoundPrecision

/-! Accumulating conditional restrictions for different labels at
different anchors, with no common support assumption. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}


set_option exponentiation.threshold 10000

def Counts (b j : ℕ) (T U : X → Finset Y) : Prop :=
  ∀ x, U x ⊆ T x ∧ (U x).Nonempty ∧
    log (((T x).card:ℝ) / (U x).card) ≤ (j:ℝ)*b^1027

variable {T U V : X → Finset Y}

theorem Counts.self (h : ∀ x, (T x).Nonempty) (b : ℕ) : Counts b 0 T T := by
  intro x
  have hp : (0:ℝ) < (T x).card := by exact_mod_cast (h x).card_pos
  exact ⟨Subset.rfl,h x,by rw [div_self hp.ne',log_one,Nat.cast_zero,zero_mul]⟩

theorem Counts.pos (h : Counts b j T U) (x : X) : (U x).Nonempty := (h x).2.1

theorem Counts.trans (hu : Counts b j T U) (hv : Counts b m U V) :
    Counts b (j+m) T V := by
  intro x
  have ht := (hu.pos x).mono (hu x).1
  have hT : (0:ℝ) < (T x).card := by exact_mod_cast ht.card_pos
  have hU : (0:ℝ) < (U x).card := by exact_mod_cast (hu.pos x).card_pos
  have hV : (0:ℝ) < (V x).card := by exact_mod_cast (hv.pos x).card_pos
  refine ⟨(hv x).1.trans (hu x).1,hv.pos x,?_⟩
  have he := add_le_add (hu x).2.2 (hv x).2.2
  rw [log_div hT.ne' hU.ne',log_div hU.ne' hV.ne'] at he
  rw [log_div hT.ne' hV.ne',Nat.cast_add]
  linarith only [he]

def work : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m+1, k => 2*k + work m (4*k)

theorem Counts.cover [Fintype Y] [Nonempty Y] (hb : 2 ≤ b) (hj : j ≤ b)
    (h : Counts b j (fun _ => univ) U) (x : X) :
    Fintype.card Y ≤ 2^(b^1201) * (U x).card := by
  apply to_cell_count hb Fintype.card_pos (h.pos x).card_pos
  have he := (h x).2.2
  rw [card_univ] at he
  apply he.trans
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj : (j:ℝ) ≤ b)
    (by positivity)).trans_eq (pow_succ' _ 1027).symm

theorem Counts.fraction [Fintype X] [Fintype Y] [Nonempty Y] (hb : 2 ≤ b) (hj : j ≤ b)
    (h : Counts b j (fun _ => univ) U) :
    Fintype.card X * Fintype.card Y ≤ 2^(b^1201) * ∑ x, (U x).card := by
  rw [← smul_eq_mul,← card_univ,← sum_const,Finset.mul_sum]
  exact sum_le_sum fun i _ => h.cover hb hj i

end LogRank.Rounds
