module

public import LogRank.FinalCounts

/-! Retention at each anchor with the improved independent-pair price.
All bounds permit a different surviving set in each row. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Ribbon

open Finset Matrix Real

variable {X Y : Type} {b j m : ℕ} {T U V : X → Finset Y}

def Counts (b j : ℕ) (T U : X → Finset Y) : Prop :=
  ∀ x, U x ⊆ T x ∧ (U x).Nonempty ∧
    log (((T x).card:ℝ) / (U x).card) ≤ (j:ℝ)*(b:ℝ)^131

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

theorem Counts.every_row [Fintype Y] [Nonempty Y] (hb : 2 ≤ b) (hj : j ≤ b)
    (ht : Counts b j (fun _ => univ) U) (i : X) :
    Fintype.card Y ≤ 2^(b^133)*(U i).card := by
  have h := (ht i).2.2
  rw [card_univ] at h
  have he := (mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ b by exact_mod_cast hj)
    (by positivity : 0 ≤ (b:ℝ)^131)).trans_eq (pow_succ' _ 131).symm
  have hx := h.trans (he.trans (Rounds.budget_log hb (by decide : 132+1 ≤ 133)))
  have hp : 0 < ((U i).card:ℝ) := by exact_mod_cast (ht.pos i).card_pos
  rw [log_le_log_iff (by positivity) (by positivity),div_le_iff₀ hp] at hx
  exact_mod_cast hx

theorem every_row [Fintype Y] [Nonempty Y] (hb : 2 ≤ b) (hj : j ≤ b)
    (ht : Counts b j (fun _ => univ) U) (i : X) :
    Fintype.card Y ≤ 2^(b^133)*(U i).card :=
  ht.every_row hb hj i

end LogRank.Ribbon
