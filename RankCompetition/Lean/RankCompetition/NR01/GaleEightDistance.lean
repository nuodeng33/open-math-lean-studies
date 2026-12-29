module

public import RankCompetition.NR01.GaleEightWitness
public import RankCompetition.NR01.Model

/-! On distances through eight the slack is strictly increasing for
every order at least seventeen. A comparison of the two distances
therefore gives a strict comparison of the two slack products. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Small

namespace Metric

open Real

def height (n d : ℕ) := cos (theta n) - cos ((2*(d:ℝ)+1) * theta n)

variable {n a b c d : ℕ}

theorem height_zero (n : ℕ) : height n 0 = 0 := by simp [height]

theorem strict (hn : 17 ≤ n) (ha : a < b) (hb : b ≤ 8) :
    height n a < height n b := by
  have hθ := positive_step (by omega : 0 < n)
  apply sub_lt_sub_left
  apply Real.cos_lt_cos_of_nonneg_of_le_pi
  · positivity
  · calc
      _ ≤ (n:ℝ) * theta n := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show 2*b+1 ≤ n by omega)) hθ.le
      _ = π := full_turn (by omega)
  apply mul_lt_mul_of_pos_right _ hθ
  exact_mod_cast (show 2*a+1 < 2*b+1 by omega)

theorem weak (hn : 17 ≤ n) (ha : a ≤ b) (hb : b ≤ 8) :
    height n a ≤ height n b := by
  rcases ha.eq_or_lt with rfl|hlt
  · exact le_rfl
  exact (strict hn hlt hb).le

theorem product (hn : 17 ≤ n) (h : Run.beats a b c d) :
    height n c * height n d < height n a * height n b := by
  obtain ⟨ha,hb,hb',hc,hd⟩ := of_decide_eq_true h
  have hx : 0 ≤ height n c := by
    rw [← height_zero n]
    exact weak hn (Nat.zero_le _) (hc.le.trans ha)
  have hy : 0 < height n b := by
    rw [← height_zero n]
    exact strict hn hb' hb
  exact (mul_le_mul_of_nonneg_left (weak hn hd hb) hx).trans_lt
    (mul_lt_mul_of_pos_right (strict hn hc ha) hy)

variable [NeZero n] {i j k l : Fin n}

theorem as_height (hj : j.val+1 < n) :
    slack n i (j+1) = height n (Run.distance i.val j.val) := by
  unfold slack entry height
  rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < n by omega),Nat.mod_eq_of_lt hj]
  push_cast
  by_cases hi : i.val ≤ j.val
  · rw [Run.distance,show i.val-(j.val+1)=0 by omega,zero_add,Nat.cast_sub hi]
    rw [show (2*(i.val:ℝ)+1-2*(j.val+1))*theta n =
      -((2*(j.val-(i.val:ℝ))+1)*theta n) by ring,Real.cos_neg]
  rw [Run.distance,show j.val-i.val=0 by omega,add_zero,
    Nat.cast_sub (by omega : j.val+1 ≤ i.val)]
  push_cast
  ring_nf

theorem contradiction (hn : 17 ≤ n) (hj : j.val+1 < n) (hl : l.val+1 < n)
    (h : Run.hit i.val j.val k.val l.val) :
    slack n i (l+1) * slack n k (j+1) < slack n i (j+1) * slack n k (l+1) := by
  rw [as_height hl,as_height hj,as_height hj,as_height hl]
  rcases Bool.or_eq_true_iff.mp h with h|h
  · exact product hn h
  rw [mul_comm]
  exact product hn h

end Metric

end RankCompetition.NR01.Gale.Small
