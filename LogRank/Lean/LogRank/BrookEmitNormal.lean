module

public import LogRank.BrookEmitGap
public import LogRank.BrookEmitMeet

/-! Normal ordering at arbitrary word length, keeping the derivative-only term exact. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] {d k n m : ℕ}
    {T : Matrix I (V × J) ℝ} {δ : ℝ}

variable {h : ℕ}

theorem commutatorGap_le {X : Tape I n → FieldOf I} {Y : Tape I (h+1) → FieldOf I}
    (hx : ∀ x, Within k (X x)) (hy : ∀ y, Within m (Y y))
    (hk : k+n ≤ d) (hm : m+(h+1) ≤ d) :
    commutatorGap d X Y ≤
      (n:ℝ) * (2^h*(d:ℝ)^h*vsq d X + 2^h*(d:ℝ)^(n-1)*vsq d Y) := by
  induction n generalizing m Y with
  | zero =>
    rw [commutatorGap,wordCross_zero hx hy hk hm,sub_self,mul_zero,Nat.cast_zero,zero_mul]
  | succ n ih =>
    have hd : 0 < d := by omega
    have hi := sum_le_sum (s := univ) fun i _ =>
      ih (fun x => hx (Match.cons i x)) (fun y => (hy y).part i)
        (by omega) (by omega)
    rw [← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum,
      ← Finset.mul_sum,← vsq_cons d X] at hi
    have hX : vsq d (fun i => raiseMany (fun x => X (Match.cons i x))) ≤
        (d:ℝ)^n * vsq d X := by
      rw [vsq_cons d X,Finset.mul_sum]
      exact sum_le_sum fun i _ => raiseMany_le (fun x => hx (Match.cons i x)) (by omega)
    rw [commutatorGap_step hx hy hk hm,Nat.succ_sub_one,Nat.cast_succ]
    refine (add_le_add hi (balance_letter hd hX (meetLetter_le hy hm))).trans ?_
    exact gap_step_le n (by positivity) (Nat.cast_nonneg _) (vsq_grad_le hy (by omega))

theorem raiseMany_normal {X : Tape I (h+1) → FieldOf I}
    (hx : ∀ x, Within k (X x)) (hk : k+(h+1) ≤ d) :
    sqMean d (raiseMany X) ≤ wordCross d X X +
      (((h:ℝ)+1)*2^h*(d:ℝ)^h)*vsq d X := by
  have hX := commutatorGap_le hx hx hk hk
  rw [commutatorGap,bracket_self,Nat.succ_sub_one,Nat.cast_succ] at hX
  linarith only [hX]

end LogRank.Square.Fast.Brook
