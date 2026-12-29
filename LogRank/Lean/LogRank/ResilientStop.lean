module

public import LogRank.ResilientTurn

/-! Stop as soon as the next rank cap falls below the requested minimum rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Resilient

open Finset Matrix LogRankConjecture Evasive
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

open Sparse
variable {g R : ℕ}

theorem walk (hg : 2 ≤ g) (hq : 2 ≤ q) (hm : R ≤ 2^n) (hr : r ≤ R)
    (stop : r*(g-1)^t < q*g^t) :
    Through n g q r (t*(fee g n+height R)+q) := by
  induction t generalizing r with
  | zero =>
    intro X Y _ _ f _ hf
    simp only [pow_zero,mul_one] at stop
    exact (computes_rank_succ f).weaken (by omega)
  | succ t ih =>
    have hx : g*retain g r+r ≤ g*r := (le_retain (by omega : 0 < g)).mp le_rfl
    have hu : retain g r ≤ r := Nat.le_of_mul_le_mul_left (by omega) (by omega : 0 < g)
    have ht : retain g r * (g-1)^t < q*g^t := by
      apply Nat.lt_of_mul_lt_mul_left (a := g)
      rw [← mul_assoc,mul_left_comm g q,← pow_succ']
      apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (show g*retain g r ≤ r*(g-1) by
        rw [Nat.mul_sub,mul_one,mul_comm r g]
        omega))
      rwa [mul_assoc,← pow_succ']
    rw [Nat.succ_mul,add_assoc,add_left_comm]
    exact turn hg hq hr hm (ih (hu.trans hr) ht) (by omega)

theorem levels (hg : 2 ≤ g) (hq : 2 ≤ q) (hm : r ≤ 2^n) (h : r < q*2^b) :
    Through n g q r (g*b*(fee g n+height r)+q) := by
  apply walk hg hq hm le_rfl
  have hh : 2*(g-1)^g ≤ g^g :=
    double_le_pow (by omega) (by omega) (by
      rw [Nat.mul_sub,mul_one,Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ (by omega))])
  rw [pow_mul,pow_mul]
  apply (Nat.mul_lt_mul_of_pos_right h (pow_pos (pow_pos (by omega : 0 < g-1) g) b)).trans_le
  rw [mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left q (Nat.pow_le_pow_left hh b)

theorem hit [Fintype X] [Fintype Y] (f : X → Y → Bool)
    (hg : 2 ≤ g) (hq : 2 ≤ q) (hm : (commMatrix f).rank ≤ 2^n)
    (h : (commMatrix f).rank < q*2^b)
    (hc : g*b*(fee g n + height (commMatrix f).rank)+q < detCommComplexity f) :
    Present f n g q :=
  Classical.byContradiction fun hn => hc.not_ge (levels hg hq hm h X Y f hn le_rfl).cost_le

end LogRank.Resilient
